import Curvature
import Transport

/-! A finite certificate for the mixed-difference hypothesis in the
transport calculation, including all corners of the cube of shifts. -/

noncomputable section
namespace Dasef.Curvature

open Finset
open scoped RealInnerProductSpace

variable {β ι E : Type*} [Fintype β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform, coordinatewise upper bound for the error budget. -/
theorem budget_le (μ ρ : β → ℝ) (a b : β → ℤ) {M : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (ha : ∀ j, |(a j : ℝ)| ≤ M) (hb : ∀ j, |(b j : ℝ)| ≤ M) :
    budget μ ρ a b ≤ ∑ j, 2 * M ^ 2 * ρ j / (μ j) ^ 2 := by
  refine sum_le_sum fun j _ => ?_
  have hM := (abs_nonneg _).trans (ha j)
  rw [abs_mul, sq M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul (ha j) (hb j) (abs_nonneg _) hM)
      (by norm_num)) (hρ j)) (sq_nonneg _)

/-- Only subsets omitting both distinguished labels occur in `Transport.Mixed`,
so a bound of `t+2` on the total number of labels suffices. -/
theorem transport_mixed (C : ℝ) (s μ ρ : β → ℝ) (x : β → ℤ)
    (d : ι → β → ℤ) (v : ι → E) (T : Finset ι) {t : ℕ} {M δ : ℝ}
    (hs : ∀ j, |s j| ≤ 1) (hμ : ∀ j, 0 < μ j) (hρ : ∀ j, 0 ≤ ρ j)
    (hr : ∀ j, 2 * ρ j ≤ μ j) (hM : 0 ≤ M) (ht : T.card ≤ t + 2)
    (hx : ∀ j, |(x j : ℝ) - μ j| ≤ ρ j - ((t : ℝ) + 2) * M)
    (hd : ∀ k ∈ T, ∀ j, |(d k j : ℝ)| ≤ M)
    (hv : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → leading s μ (d i) (d j) = ⟪v i, v j⟫)
    (hb : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → budget μ ρ (d i) (d j) ≤ δ) :
    Transport.Mixed (potential C s) x d v T δ := by
  classical
  intro i hi j hj hij U hU hiU hjU
  have hcard : U.card ≤ t := by
    have hsub : insert i (insert j U) ⊆ T :=
      insert_subset_iff.mpr ⟨hi, insert_subset_iff.mpr ⟨hj, hU⟩⟩
    have hu := (card_le_card hsub).trans ht
    have hne : i ∉ insert j U := by simp [hij, hiU]
    rw [card_insert_of_notMem hne, card_insert_of_notMem hjU] at hu
    omega
  rw [← hv i hi j hj hij]
  exact (shifted C s μ ρ x (d i) (d j) d U hs hμ hρ hr hM hcard hx
    (hd i hi) (hd j hj) (fun k hk => hd k (hU hk))).trans (hb i hi j hj hij)

#print axioms budget_le
#print axioms transport_mixed

end Dasef.Curvature
