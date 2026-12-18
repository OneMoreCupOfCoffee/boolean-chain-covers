import CornerSizes
import Mathlib.Tactic.FieldSimp

/-! Simultaneous moment and row-size inequalities for the balanced
marker estimate. The alphabet may grow with n at the seed scale. -/
noncomputable section
namespace Dasef.Drift
open Filter Real Corner

def scale (n : ℕ) := (n:ℝ)^(1/20:ℝ)

def seedCount (n : ℕ) := ⌈(n:ℝ)^(3/5:ℝ)⌉₊

theorem scale_limit : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop

theorem reserve {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let x := scale n
      0 < 1/x ∧ 1/x ≤ 1 ∧ 1/x*C ≤ 4 ∧ 8 ≤ 1/x*x^3 ∧
        x ≤ (regionSize n:ℝ) ∧
        ∀ M : ℝ, 0 ≤ M → M ≤ D * seedCount n →
          M ≤ 2*D*x^12 ∧ C * (x^3 * M) ≤ regionSize n := by
  filter_upwards [scale_limit.eventually (eventually_ge_atTop 8),
    scale_limit.eventually (eventually_ge_atTop C),
    scale_limit.eventually (eventually_ge_atTop (4*C*D))] with n hx hc hd
  let x := scale n
  change 8 ≤ x at hx
  change C ≤ x at hc
  change 4*C*D ≤ x at hd
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have h₁ : x^12 = (n:ℝ)^(3/5:ℝ) := by
    unfold x scale
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₂ : x^18 = (n:ℝ)^(9/10:ℝ) := by
    unfold x scale
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₃ : x + x ≤ x^18 := calc
    _ ≤ x^2 := by nlinarith
    _ ≤ x^18 := pow_le_pow_right₀ hx₁ (by decide)
  have h₄ : x^18 < (regionSize n:ℝ) + 1 := by rw [h₂]; exact Nat.lt_floor_add_one _
  refine ⟨by positivity, (div_le_one hx₀).mpr hx₁, ?_, ?_, by linarith, ?_⟩
  · change 1/x*C ≤ 4
    rw [div_mul_eq_mul_div, div_le_iff₀ hx₀]
    linarith
  · change 8 ≤ 1/x*x^3
    rw [show 1/x*x^3 = x^2 by field_simp]
    nlinarith
  · intro M hM hm
    have h₅ : (seedCount n:ℝ) ≤ 2*x^12 := by
      unfold seedCount
      rw [← h₁]
      linarith [Nat.ceil_lt_add_one (show 0 ≤ x^12 by positivity), one_le_pow₀ (n := 12) hx₁]
    have h₆ : M ≤ 2*D*x^12 := by linarith [mul_le_mul_of_nonneg_left h₅ hD.le]
    refine ⟨h₆,?_⟩
    calc
      _ ≤ C * (x^3 * (2*D*x^12)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ (by positivity)) hC.le
      _ = 4*C*D*x^15/2 := by ring
      _ ≤ x*x^15/2 := by gcongr
      _ = x^16/2 := by ring
      _ ≤ x^18/2 := div_le_div_of_nonneg_right (pow_le_pow_right₀ hx₁ (by decide)) (by norm_num)
      _ ≤ (regionSize n:ℝ) := by linarith

#print axioms scale_limit
#print axioms reserve
end Dasef.Drift
