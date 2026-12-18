# Reproducing the checks

**Covering fixed-length chains in the Boolean lattice at the balanced bound** · Nicholas Beauchamp · v1

[Question.lean](checks/Question.lean) states the problem. [Unindexed.lean](checks/Unindexed.lean) compares the two ways to describe a target. [ExplicitRatio.lean](proof/ExplicitRatio.lean) proves the ordered limit. [Seal.lean](checks/Seal.lean) gives both limits in one theorem. The finite bounds and the comparison with weak flags have separate source checks.

The Boolean project contains 369 proof modules. The original audit covers 1,384 public declarations. A separate check covers 22 review theorems. The portable proof includes the ordered and unindexed limits. The mathematical target of the portable check is `Review.certified`. Compare the [printed declarations](evidence/export/readback.txt) with the stated result, including the order of quantifiers. The [tool record](evidence/export/tools.json) fixes the exporter and checker revisions.

## Verify the files and the exported proof

Use a clean directory with Python 3.11 or later. The [release](https://github.com/OneMoreCupOfCoffee/boolean-chain-covers/releases/tag/v1) lists the SHA-256 of each asset in SHA256SUMS.txt. Extract the archive ending in `-lean-supplement.zip` for the proof replay. The repository contains the sources and check records. Only the release supplement includes the large file `evidence/export/proof.ndjson`.

From the extracted root run the following commands, replacing PATH_TO_NANODA with the absolute path to a trusted checker. The first command also works from a clean clone. Run it before creating any new files in the tree.

~~~text
python -I -B verify.py audit
python -I -B verify.py nanoda PATH_TO_NANODA
~~~

To build [Nanoda](https://github.com/ammkrn/nanoda_lib) separately, use Git, Rust and Cargo outside the source directory.

~~~text
git clone https://github.com/ammkrn/nanoda_lib.git nanoda
git -C nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --release --locked --manifest-path nanoda/Cargo.toml
~~~

The binary is `nanoda/target/release/nanoda_bin`, with an additional .exe extension on Windows. Allow disk space for a temporary copy of the proof. Lean and Mathlib are unnecessary for this step.

The [replay script](checks/portable.py) compares checksums and printed declarations. The recorded [Nanoda result](evidence/export/nanoda.log) reads “Checked 27911 declarations with no errors”. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The script changes the final theorem’s proof to its type in a temporary copy. The checker should accept the original and reject the copy with a type comparison error. Investigate any other cause of rejection.

The [Lean4Lean record](evidence/export/lean4lean.log) comes from a separate replay. The two tools count different objects and the sets of dependencies overlap. The totals cannot be added.

## What the theorem says

Fix an integer r at least two. For each positive tolerance, all sufficiently large ground sets admit a family covering every r-member chain with at most (1 + ε) M(n,r) chains, where ε is the tolerance and M(n,r) is the size of the largest layer. The same covering chain must contain every set of a given target. A different target can use a different chain. The length stays fixed as n grows. Exact equality for every n and efficient construction are separate questions.

Compare [Nagy and Patkós, Definition 1.1 and Question 4.1](https://arxiv.org/pdf/2606.29385v2). Inspect each of the following files before reading its proof.

- [proof/ExplicitRatio.lean](proof/ExplicitRatio.lean) states the limit with ordinary Mathlib objects.
- [checks/Question.lean](checks/Question.lean) and [checks/Unindexed.lean](checks/Unindexed.lean) compare lists with sets of comparable subsets. The comparison is for every candidate family. [checks/Seal.lean](checks/Seal.lean) requires both limits from the one mathematical proof.
- [checks/FiniteCover.lean](checks/FiniteCover.lean) and [checks/FiniteRange.lean](checks/FiniteRange.lean) prove the finite existence and attainment statements. The maximum in the paper is taken only for positive r at most n + 1. For r greater than n + 1 no admissible profile exists. Lean's natural supremum of the empty set is zero.
- [checks/FiniteBounds.lean](checks/FiniteBounds.lean) proves the lower bound for every profile with positive internal gaps, the finite upper bound n!, equality at r = n + 1 and the explicit family statement in Review.concrete_cover. It imports the original proof and the additional checks. The permitted axioms are propext, Classical.choice and Quot.sound.

- [checks/WeakFlags.lean](checks/WeakFlags.lean) compares strict flags, weakly increasing sequences and word covers. Review.strict_iff_weak works for each family separately. Review.coverage_range proves that the permutation and word requirements agree for every family exactly when r ≤ n + 1.

## Reproduce the main proof

Use a disposable workspace with Python 3.11, Git and the official [Lean 4.34.0 release](https://github.com/leanprover/lean4/releases/tag/v4.34.0). The release must identify commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b. Keep file bytes intact, including line endings. The script checks [audit.json](proof/audit.json) for Mathlib and all eight other dependency revisions. It fetches these libraries and uses Mathlib's binary cache. It compiles every local proof module from source, with warnings treated as errors, then uses the same Lean kernel to replay the project against the imported libraries.

Work from this directory. Choose a new short work path outside the source tree. In PowerShell on Windows use

```powershell
$w = 'C:\flag-test'
$lean = 'C:\lean434\bin\lean.exe'
py -3.11 -B reproduce.py --work $w --lean $lean --jobs 4
```

On Unix-like systems with the pinned distribution already installed, the corresponding command is

```sh
python3.11 -B reproduce.py --work "$HOME/flag-test" --lean "$(lean --print-prefix)/bin/lean" --jobs 4
```

Windows was the locally tested platform. The first run requires network access. For an interrupted download use the same command with --resume. After provisioning, --offline uses the local libraries. The build checks 369 source modules and 1,384 public theorems. Of the 369 files, 364 are in the import closure of ExplicitRatio. Two generated partial helpers are omitted in the standard replay and their use by any checked safe declaration is rejected. Check for both final success lines.

```text
Kernel replay passed including Dasef.FlagLimit.explicit_ratio
369 modules, 1384 public declarations. Axiom audit passed.
```

## Reproduce the extra checks

After a successful main run, use a fresh output folder for each step. The following command rebuilds the unchanged proof with a copy of the verification script which also saves the compiled objects after replay. It writes the object hashes only after the original audit succeeds.

```powershell
py -3.11 -B checks\rebuild.py . $w $lean "$w\retained" --jobs 4
py -3.11 -B checks\finite.py $w $lean "$w\retained" "$w\bounds"
```

The second command compiles 22 review theorems. The first four modules it compiles have no solution modules on their search path. The last three link against the checked solution. The program verifies the list of theorems, their axiom reports and the original source hashes.

For optional additional checks, install Rust with Cargo and a native linker. Make sure cargo is on the current shell's PATH. For an existing rustup installation on Windows, the executable is typically in the user's .cargo\bin directory. Use a clean directory for generated outputs. The preparation step needs network access. It builds pinned versions of Lean4Lean, lean4export and Nanoda. See [the build script](checks/prepare.py) for the exact commits.

```powershell
py -3.11 -B checks\prepare.py $w $lean
py -3.11 -B checks\cross.py $w $lean "$w\retained" "$w\combined"
py -3.11 -B checks\negative.py "$w\combined" "$w\nanoda\target\release\nanoda_bin.exe"
py -3.11 -B checks\finite.py $w $lean "$w\retained" "$w\bounds-rust" --rust
```

[Lean4Lean](https://github.com/digama0/lean4lean) replays the dependencies of Review.certified into an empty environment. Its implementation is derived from Lean's kernel and may share errors. [Nanoda](https://github.com/ammkrn/nanoda_lib) in Rust checks the [lean4export](https://github.com/leanprover/lean4export) output with an explicit allow-list of three axioms. The negative control intentionally substitutes the proposition for its proof in a temporary export. A definitional equality failure is the expected rejection. The last command also checks the export with all 22 review theorems selected. The exports overlap. Counts must not be added. Read the printed statements and compare the quantifiers with the question.

## Reading the proof files

The review modules in checks are separate from the original proof. Earlier explanatory comments in some original files refer to Appendices A through D or a project ledger. These refer to earlier working arguments. No separate appendix or ledger is needed for reproduction. In particular, the shifted-mass estimate mentioned in Bridge is supplied by Window.shift_mass and LayerBound.transfer. The task described in JointContract is addressed by the direct rounding argument in Nibble and its application in JointGrid. Some intermediate theorems take hypotheses later discharged in separate files. The final statement has no such hypotheses.

For a mathematical review, check the unconditional average before observing the markers, the probability mass in each translated destination layer, the common sample space for all retained tiles in a partition and the order of the limits. The paper describes substantial AI assistance. The checks ran locally and cannot establish priority or validate every detail of the exposition. If reproducing the work independently, please report the source digest, operating system, tool versions, commands, changes, first failure or final output, and any discrepancy with your reading of the proposed statement.

## Interpreting the checks

The local checks depend on the stated compiler, libraries and checker implementations. A proof replay cannot establish mathematical priority or confirm that every explanatory step in the article accurately describes the formal proof. For a reproduction report, include the platform, source digest, tool versions, commands and first discrepancy or final result.

Nicholas Beauchamp directed the investigation of simultaneous coverage and requested formal verification. OpenAI Codex developed the construction, estimates and proof, wrote the Lean and verification code, searched the literature and drafted and revised the paper. Anthropic Claude commented on the statement and parts of an earlier argument.

The text is primarily AI-generated. At release, the contributor reported that no part of the mathematical contribution had been both checked and understood by a human. All reported proof checks are local. Independent reproduction, specialist review and assessment of priority remain open.

The portable export includes declarations from Lean, Mathlib and their dependencies. The [notices directory](notices/) gives the corresponding third-party terms and source revisions.
