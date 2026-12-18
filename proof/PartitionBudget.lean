import Partition

/-! Combine two exceptional terms with slack on the reciprocal of the
weakened retained estimate. The same tolerance controls each term. -/
noncomputable section
namespace Dasef.Partition
open Finset Filter Corner

def allowance (ε : ℝ) := min (ε / 10) (1/4)

theorem allowance_pos {ε : ℝ} (he : 0 < ε) : 0 < allowance ε := by
  unfold allowance
  positivity

theorem allowance_lt_one (ε : ℝ) : allowance ε < 1 :=
  lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1:ℝ)/4 < 1)

theorem combine {ε : ℝ} (he : 0 < ε) :
    2 * allowance ε + (1 + allowance ε)^2 / (1 - allowance ε) ≤ 1 + ε := by
  have ha := (allowance_pos he).le
  have hb : allowance ε ≤ 1/4 := min_le_right _ _
  have hc : allowance ε ≤ ε/10 := min_le_left _ _
  have ht : (1 + allowance ε)^2 / (1 - allowance ε) ≤ 1 + 8 * allowance ε := by
    apply (div_le_iff₀ (sub_pos.mpr (allowance_lt_one ε))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb ha]
  linarith

theorem budget (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ M : ℝ, 0 ≤ M →
      allowance ε * M + allowance ε * M +
        (∑ p : Setoid (Fin r), (1 + allowance ε) * M * price (buckets K) K p /
          (1 - allowance ε)) ≤ (1 + ε) * M := by
  filter_upwards [eventual r (allowance_pos he)] with K hk
  intro M hM
  have hd := allowance_pos he
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (1 + allowance ε) * M))
    (sub_pos.mpr (allowance_lt_one ε)).le
  rw [← sum_div,← mul_sum]
  calc
    _ ≤ allowance ε * M + allowance ε * M +
        (1 + allowance ε) * M * (1 + allowance ε) / (1 - allowance ε) :=
      add_le_add le_rfl h
    _ = (2 * allowance ε + (1 + allowance ε)^2 / (1 - allowance ε)) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (combine he) hM

#print axioms allowance_pos
#print axioms allowance_lt_one
#print axioms combine
#print axioms budget
end Dasef.Partition
