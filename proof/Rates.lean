import Edge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Parameters used to turn the explicit finite inequalities into powers.
Set K=t^16, groups=t^20 and the threshold ε=1/t. -/
namespace Dasef.Rates
open Filter Topology Real
noncomputable section

/-- Per-move norm at most H/t^6, at most R t^16 slots. -/
theorem variance {R N t A H : ℝ} (ht : 0 < t) (hR : 0 ≤ R) 
    (hS : N ≤ R * t ^ 16) (hA : 0 ≤ A) (h : A ≤ H / t ^ 6) :
    N * (4 * R * A^2)^2 ≤ (16 * R^3 * H^4) * ((1/t)^4)^2 := by
  calc
    _ ≤ R*t^16 * (4 * R * (H/t^6)^2)^2 := by gcongr
    _ = _ := by field_simp; ring

theorem mean {u d g C R t : ℝ} (ht : 1 ≤ t) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (huC : u ≤ C) (hdR : d ≤ R) (hg : t ^ 20 / 2 ≤ g) :
    |u * d / g| ≤ 2 * C * R * (1/t)^4 := by
  have ht0 : 0 < t := by linarith
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  have hC := hu.trans huC
  have hR := hd.trans hdR
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (C * R) / (t^20 / 2) := by gcongr
    _ = 2 * C * R * (1/t)^20 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (one_div_le_one_div_of_le zero_lt_one ht |>.trans_eq (one_div_one)) (by decide)) (by positivity)

theorem arbitrary_power {ε : ℝ} (hp : 0 < ε) (hε : ε ≤ 1)
    {m A : ℕ} (hm : 8*A < m) :
    ε^(2*m) ≤ ε * (1 / ((1/ε)^16))^A := by
  rw [one_div, one_div, ← inv_pow, inv_inv, ← pow_mul, ← pow_succ']
  exact pow_le_pow_of_le_one hp.le hε (by omega)

/-- At fixed moment order and fixed positive threshold only the mass
deficit and the local curvature error have to vanish. -/
theorem error_limit {δ η : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (m : ℕ) (W ε : ℝ) (_hp : 0 < ε) :
    Tendsto (fun n => 2 ^ (2*m) * (W * (η n + (exp (((2*m : ℕ) : ℝ)^2 * δ n) - 1)))
      / ε ^ (2*m)) atTop (𝓝 0) := by
  have h := (((hd.const_mul (((2*m : ℕ) : ℝ)^2)).rexp).sub_const 1)
  have r := ((he.add h).const_mul W).const_mul ((2 : ℝ) ^ (2*m))
  simpa using (r.div_const (ε ^ (2*m)))

/-- Explicit iteration: first n tends to infinity, then the threshold tends to zero. -/
theorem eventually_small {δ η : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (he : Tendsto η atTop (𝓝 0))
    (m : ℕ) (W ε : ℝ) (hp : 0 < ε) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, 2 ^ (2*m) * (W * (η n + (exp (((2*m : ℕ) : ℝ)^2 * δ n) - 1)))
      / ε ^ (2*m) < τ :=
  (error_limit hd he m W ε hp).eventually (gt_mem_nhds hτ)

#print axioms variance
#print axioms mean
#print axioms arbitrary_power
#print axioms error_limit
#print axioms eventually_small
end
end Dasef.Rates
