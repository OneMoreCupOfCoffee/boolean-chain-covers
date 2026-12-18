import SeedDecay
import DriftReserve
import CornerReady

/-! The bound on discarded words survives both the polynomial plan
count and the cost of comparison with a maximum layer. -/
noncomputable section
namespace Dasef.Roster
open Filter Topology Real Corner SeedDecay

theorem decay (r K c : ℕ) {T ε : ℝ} (ht : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let w := length T K n - 1
      ((n:ℝ)+1)^(r+1) * ((c:ℝ) * (↑(w+1:ℕ):ℝ)^r) *
        exp (-(Drift.seedCount n:ℝ) * (deficit n)^2 / (4*↑(w+1:ℕ))) ≤ ε := by
  let C := 2*T+1
  have hC : 0 < C := by unfold C; positivity
  have hlim : Tendsto (fun n : ℕ =>
      (2*(n:ℝ))^(r+1)*((c:ℝ)*(C*n)^r) * envelope C n) atTop (𝓝 0) := by
    have h := (envelope_limit hC ((r+1+r:ℕ):ℝ)).const_mul
      ((2:ℝ)^(r+1)*c*C^r)
    rw [mul_zero] at h
    refine h.congr ?_
    intro n
    rw [Real.rpow_natCast,pow_add,mul_pow,mul_pow]
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n he hn
  let w := length T K n - 1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.one_le_sqrt.mpr hn1
  have hsq : √(n:ℝ) ≤ n := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hh : (↑(w+1:ℕ):ℝ) ≤ C * √(n:ℝ) := by
    have h₁ : (length T K n:ℝ) ≤ 2*T*√(n:ℝ) := by
      refine (Nat.floor_le (by positivity : 0 ≤ 2*T*√(n:ℝ)/K)).trans ?_
      by_cases hk : K = 0
      · subst K; simp; positivity
      · exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
    have h₂ : (w:ℝ) ≤ length T K n := Nat.cast_le.mpr (Nat.sub_le _ _)
    rw [Nat.cast_succ]
    unfold C
    linarith
  have hd : (n:ℝ) ^ (3/5:ℝ) ≤ Drift.seedCount n := Nat.le_ceil _
  refine le_trans ?_ he.le
  exact mul_le_mul (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith) _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (hh.trans (mul_le_mul_of_nonneg_left hsq hC.le)) _) (by positivity))
    (by positivity) (by positivity)) (exponent_bound hn (by positivity) hd hh)
      (by positivity) (by positivity)

#print axioms decay
end Dasef.Roster
