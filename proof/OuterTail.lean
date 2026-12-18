import OuterTailBox
import OuterTailSmall

/-! A fixed central box carries at least half the word volume. Its number
of possible cumulative ranks is at most a constant times (sqrt n)^r. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Real Filter
open scoped Classical

theorem width_bound {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 0 < n) :
    (width n U : ℝ) ≤ (2*U+2)*sqrt n := by
  have hs : 1 ≤ sqrt (n:ℝ) := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using sqrt_le_sqrt h
  rw [width,Nat.cast_add,Nat.cast_ofNat]
  linarith [Nat.floor_le (show 0 ≤ 2*U*sqrt n by positivity)]

theorem volume (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Fintype.card (Word n r) : ℝ) ≤ C * (Real.sqrt n)^r * Balance.coefficient r n := by
  obtain ⟨U,hU,ht⟩ := small r (by norm_num : (0:ℝ) < 1/2)
  refine ⟨2 * (2*U+2)^r,by positivity,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with n h hn
  have htotal : ((univ \ tail r n U).card : ℝ) + (tail r n U).card =
      (Fintype.card (Word n r) : ℝ) := by
    rw [← Nat.cast_add,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  calc
    _ ≤ 2 * ((univ \ tail r n U).card : ℝ) := by linarith
    _ ≤ 2 * ((width n U : ℝ)^r * Balance.coefficient r n) := by
      exact mul_le_mul_of_nonneg_left (count_box r n U) (by norm_num)
    _ ≤ 2 * (((2*U+2)*sqrt n)^r * Balance.coefficient r n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (width_bound hU.le hn) r) (Nat.cast_nonneg _))
          (by norm_num)
    _ = _ := by rw [mul_pow]; ring

#print axioms width_bound
#print axioms volume
end Dasef.Outer
