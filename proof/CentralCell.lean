import CentralWord
import HullCollect
import HullRanks

/-! Build the safe family of a cell directly from its eligible words.
No requirement that the canonical mask is itself an eligible word. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  (p : Prepared r K n T ε) (t : Fin r → Fin K)

def Margins (r K n : ℕ) (T : ℝ) : Prop :=
  ∀ (t : Fin r → Fin K) (a : Fin r → ℕ), (∀ j, a j ≤ length T K n) →
    ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧ ∀ j, Fibre.initial m j =
      ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*Real.sqrt (n:ℝ)⌋₊ +
        (t j).val * length T K n + a j

structure Family where
  c : Cell p.s.reg T t p.s.M
  label : c.L.rule = Decode.rule p.s.reg
  upper : ∀ a j, 4*((c.B a j).k+(c.B a j).w) ≤ 3*(c.B a j).f
  witness : ∀ a, ∃ z, eligible p t (c.d.fill a z)
  covers : ∀ x, eligible p t x → ∃ a z, c.d.fill a z = x

theorem left_count {X : Type} {B : X → Fin r → Band}
    (d : Frame B (pool p.s.reg)) (a : X) (z : ∀ i, Finset (Fin (B a i).f)) (i : Fin r) :
    (z i).card = Safe.observed p.s.reg (d.fill a z) (d.block a i) (left i) := by
  rw [Hull.left_count d a z i]
  unfold Safe.observed
  apply congrArg Finset.card
  ext k
  simp

set_option maxHeartbeats 500000 in
theorem make (hm : Margins r K n T) : Nonempty (Family p t) := by
  obtain ⟨X,finite,B,d,L,x,hrule,hgood,hfit,hblock,hfill,hcover⟩ :=
    Hull.collect p.s.reg (Decode.rule p.s.reg) (Decode.injective p.s.reg)
      (Decode.stable p.s.reg) (eligible p t) (property := fit p t) (bands p t)
  choose m htot hstart using (fun c : Face r => hm t (offset T K n c)
    (fun j => by unfold offset; split <;> omega))
  have hf (j : Fin r) : Fibre.initial (m (first r)) j = origin p t j := by
    rw [origin,p.s.base.2]
    simpa only [first,offset,Bool.false_eq_true,↓reduceIte,add_zero] using hstart (first r) j
  have hbase (a : X) (j : Fin r) :
      Fibre.initial (Layers.tally (d.base a)) j + (B a j).k = Fibre.initial (m (first r)) j := by
    obtain ⟨z,hz⟩ := hfill a
    obtain ⟨l,hl,he⟩ := (hfit a j).2.2.2
    have hh := congrFun (Hull.fill_ranks d a z) j
    rw [hz,Pi.add_apply] at hh
    have hc := left_count p d a z j
    rw [hz,hblock] at hc
    rw [hf]
    omega
  let c : Cell p.s.reg T t p.s.M :=
    ⟨X,B,d,L,fun a i => by rw [hblock]; exact Decode.cut _ _ i,
      fun a i => (hfit a i).1,fun a i => (hfit a i).2.1,
      m,htot,hstart,hbase,fun c => p.s.max _ (htot c)⟩
  refine ⟨⟨c,hrule,fun a i => (hfit a i).2.2.1,?_,hcover⟩⟩
  intro a
  obtain ⟨z,hz⟩ := hfill a
  exact ⟨z,hz.symm ▸ hgood a⟩

#print axioms left_count
#print axioms make
end Dasef.Central
