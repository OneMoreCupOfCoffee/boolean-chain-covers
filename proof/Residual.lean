import Ratios

namespace Dasef.Ratios
open Finset

/-- The reverse main-block move leaves one unit per earlier marker in
the margin. The correction is valid on either side of the central layer. -/
theorem residual {C : Type} [Fintype C] (x : ℕ → C → ℕ) (n : ℕ) {l u ε : ℝ}
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hlu : l ≤ u + 1)
    (hstep : ∀ k < n, ∃ i j, Fits (x k) (x (k+1)) (some (i, j, 1)))
    (hwin : ∀ k < n, ∀ c, l ≤ (x k c : ℝ) ∧ (x k c : ℝ) ≤ u)
    (hgap : n * (u + 1 - l) ≤ ε * (u + 1)) :
    1 - ε ≤ (Nat.multinomial univ (x n) : ℝ) / Nat.multinomial univ (x 0) := by
  have hu1 : 0 < u + 1 := by positivity
  have ha : 0 ≤ l / (u + 1) := by positivity
  have hu' : l / (u + 1) ≤ 1 := (div_le_one hu1).mpr hlu
  have h (k : ℕ) : 1 - k * (1 - l/(u+1)) ≤ (l / (u + 1)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih ha)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1 - l/(u+1)))]
  have he : (n : ℝ) * (1 - l/(u+1)) ≤ ε := by
    rw [show 1 - l / (u+1) = (u+1-l)/(u+1) by field_simp, ← mul_div_assoc]
    exact (div_le_iff₀ hu1).mpr hgap
  exact (sub_le_sub_left he 1).trans ((h n).trans (marker_bounds x n hl hu hstep hwin).1)

#print axioms residual
end Dasef.Ratios
