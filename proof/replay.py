"""Optional additional kernel replay using the pinned Lean distribution.

Run on the private .olean directory produced by a clean verify.py build.
This uses the very same kernel. It is not an independent implementation.
"""
from pathlib import Path
import argparse, subprocess, tempfile
import run, verify

LEAN = r'''
import Lean.CoreM
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [deps, mods] := args | throw <| IO.userError "two files required"
  let imports : Array Import := (← IO.FS.lines deps).map fun s => {module := s.toName}
  let targets := (← IO.FS.lines mods)
  let mathlib ← importModules imports {}
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut shared := 0
  for m in targets do
    let name := m.toName
    let file ← findOLean name
    let parts ← readModuleDataParts #[file]
    let some (part, _) := parts.back? | throw <| IO.userError s!"empty {name}"
    for ci in part.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"local axiom {ci.name}"
      if ci.isPartial || ci.isUnsafe then
        IO.println s!"Kernel replay omits {m} {ci.name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}"
        unless !ci.isUnsafe && ci.isPartial && (ci.name == `Dasef.Designation.moves._unsafe_rec ||
          ci.name == `Dasef.Path.play._unsafe_rec) do
          throw <| IO.userError s!"unexpected omission {ci.name}"
        skipped := skipped + 1
      -- Lean can generate the same equation lemma on demand in several modules.
      if let some prev := defs[ci.name]? <|> mathlib.find? ci.name then
        match ci, prev with
        | .thmInfo a, .thmInfo b =>
          unless a == b do throw <| IO.userError s!"different theorem bodies {ci.name}"
          shared := shared + 1
          continue
        | _, _ => throw <| IO.userError s!"non-theorem duplicate {ci.name}"
      defs := defs.insert ci.name ci
  IO.println s!"Replaying {targets.size} modules, {defs.size} constants, {shared} identical repeat theorems, {skipped} unsafe or partial"
  let checked ← mathlib.toKernelEnv.replay defs
  for (_, ci) in defs.toList do
    if !ci.isPartial && !ci.isUnsafe then
      for dep in ci.getUsedConstantsAsSet do
        if let some other := defs[dep]? then
          if other.isPartial || other.isUnsafe then
            throw <| IO.userError s!"{ci.name} depends on omitted {dep}"
    unless ci.isPartial || ci.isUnsafe || (checked.find? ci.name).isSome do
      throw <| IO.userError s!"missing {ci.name}"
  unless (checked.find? `Dasef.FlagLimit.explicit_ratio).isSome do
    throw <| IO.userError "missing final theorem"
  IO.println "Kernel replay passed including Dasef.FlagLimit.explicit_ratio"
'''

def replay(build: Path):
    files = sorted(run.here.glob("*.lean"))
    for f in files:
        if not (build / (f.stem+".olean")).exists() or (build/f.name).read_bytes()!=f.read_bytes():
            raise ValueError("Clean build required for "+f.name)
    external = sorted({dep for f in files for dep in verify.proof_info(f)[1] if dep.startswith("Mathlib.")})
    with tempfile.TemporaryDirectory(prefix="flag-kernel-") as tmp:
        d=Path(tmp)
        (d/"ReplayProject.lean").write_text(LEAN,encoding="utf8")
        (d/"imports").write_text("\n".join(external),encoding="utf8",newline="\n")
        (d/"targets").write_text("\n".join(f.stem for f in files),encoding="utf8",newline="\n")
        subprocess.run([run.binary,"--run","ReplayProject.lean","imports","targets"],cwd=d,env=run.env(build),check=True)
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("build", type=Path)
    replay(ap.parse_args().build.resolve())
