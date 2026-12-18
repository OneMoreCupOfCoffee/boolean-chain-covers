import OuterFit
import OuterScale
import OuterFrame
import OuterRelax

/-! Price a complete exterior half-space with the relaxed tail.
Only membership of the representative in the smaller half-space is
needed. Comparison words in the relaxed tail may themselves be bad. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

variable [NeZero (Stamp.modulus r K n)] (p : Prepared r K n T ε) (U : ℝ) (a : Side r)

theorem on_side (L : ℕ) (hL : 1 ≤ L) (hl : (L:ℝ) ≤ Real.sqrt n) (hw : Wide r K n L) :
    ∃ P : Central.Perms n, L^r * P.card ≤ 2^r * (tail r n U).card ∧
      ∀ x, good p U a x → Central.hits P x := by
  obtain ⟨X,finite,B,d,Lb,x,_,_,hfit,hblock,hfill,hcover⟩ :=
    Hull.collect p.s.reg (Decode.rule p.s.reg) (Decode.injective p.s.reg)
      (Decode.stable p.s.reg) (good p U a) (property := fit p U a) (bands p U a)
  have key (y : X) (i : Fin r) (k : ℕ) (hk : k ≤ (B y i).f) :
      ((B y i).k ≤ k ∧ k ≤ (B y i).k + (B y i).w) ↔
        far n U a i (rank (d.base y) i + k) := by
    rw [← recover p d (x y) y (hblock y) (hfill y) i]
    exact (hfit y i).2 k hk
  refine frame (good p U a) B d Lb ?_ L hL
    (fun y i => hw _ (hfit y i).1) (tail r n U) ?_
  · intro u hu
    obtain ⟨y,z,hz⟩ := hcover u hu
    refine ⟨y,z,hz,?_⟩
    intro i
    have he : (z i).card ≤ (B y i).f := (card_le_univ _).trans_eq (Fintype.card_fin _)
    apply (key y i _ he).mpr
    rw [← rank_fill p d y z i,hz]
    exact hu.2 i
  · intro y z hz
    let i := a.1
    have hf := (B y i).feasible
    have hp := (B y i).pivot_band
    have hfar := (key y i (B y i).pivot (hp.2.trans hf)).mp hp
    obtain ⟨hs,ht⟩ := (mem_near _ _ _).mp (hz i)
    apply relax (d.fill y z) a hfar hl
    · rw [rank_fill p d y z a.1]
      exact (Nat.add_le_add_left hs _).trans_eq (Nat.add_assoc _ _ _).symm
    · rw [rank_fill p d y z a.1]
      exact (Nat.add_le_add_left ht _).trans_eq (Nat.add_assoc _ _ _).symm

#print axioms on_side
end Dasef.Outer
