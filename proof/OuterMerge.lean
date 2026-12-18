import OuterSides
import OuterBill

/-! Choose the exceptional permutations once for the auxiliary
layout. Use the same small tail and comparison length on all sides. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

open Real

def Distant (U : ℝ) (x : Word n r) := ∃ a : Side r, ∀ i, far n U a i (rank x i)

theorem auxiliary [NeZero (Stamp.modulus r K n)] {δ : ℝ} (p : Prepared r K n 1 (δ/4))
    {A C η : ℝ} {L : ℕ} (hC : 0 < C) (hη : 0 < η) (hcost : factor r C A * η ≤ δ/2)
    (hL : 1 ≤ L) (hl : (L:ℝ) ≤ √(n:ℝ)) (hA : √(n:ℝ) ≤ A*L) (hw : Wide r K n L)
    (hv : (Fintype.card (Word n r):ℝ) ≤ C * (√(n:ℝ))^r * Balance.coefficient r n)
    (ht : ((tail r n U).card:ℝ) ≤ η * Fintype.card (Word n r)) :
    ∃ Q : Central.Perms n, (Q.card:ℝ) ≤ δ * Balance.coefficient r n ∧
      ∀ x : Word n r, Distant U x → Central.hits Q x := by
  obtain ⟨E,hE,he⟩ := Prefix.pay_words (exceptions p.s)
  choose P hp h using fun a : Side r => on_side p U a L hL hl hw
  have hb := (bill P hC hη hL hA hv ht hp).trans
    (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _))
  have hx := (Nat.cast_le.mpr hE).trans p.small
  rw [Balance.agreement p.s.max p.s.attained] at hx
  refine ⟨E ∪ univ.biUnion P,?_,?_⟩
  · have hq : ((E ∪ univ.biUnion P).card:ℝ) ≤ E.card + ((univ.biUnion P).card:ℝ) := by
      exact_mod_cast card_union_le E (univ.biUnion P)
    linarith
  rintro x ⟨a,ha⟩
  by_cases hg : x ∈ exceptions p.s
  · obtain ⟨σ,hσ,hy⟩ := he x hg
    exact ⟨σ,mem_union_left _ hσ,hy⟩
  obtain ⟨σ,hσ,hy⟩ := h a x ⟨hg,ha⟩
  exact ⟨σ,mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hσ⟩),hy⟩

#print axioms auxiliary
end Dasef.Outer
