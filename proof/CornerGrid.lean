import Power
import CornerDecay

/-! The two limits at grid scale for the current and earlier exclusions.
The moment coefficient must be uniform. The error rates at fixed K can
depend arbitrarily on K. -/
noncomputable section
namespace Dasef.Corner
open Filter Topology Real Finset

def perCell (r K : ℕ) (M p J : ℝ) :=
  (1+1/root K) * ((⌈root K^20⌉₊:ℝ)^r * (M*p) +
    2^r * (M * (2*J*exp (-(root K^8/56)))))

theorem grid {K r : ℕ} (hk : 0 < K) (ht : 1 ≤ root K)
    {M p J : ℝ} (hm : 0 < M) (hp : 0 ≤ p)
    (hpower : p ≤ (1/(K:ℝ))^(3*r+3))
    (hj : 0 ≤ J) (hpool : J ≤ (r:ℝ)^2 * (⌈root K^20⌉₊:ℝ))
    (cost : (Fin r → Fin K) → ℝ)
    (hc : ∀ a, cost a ≤ perCell r K M p J) :
    (K:ℝ)^2 * (∑ a, cost a) ≤ M * upper r K := by
  have h := sum_le_sum (s := univ) fun a _ => hc a
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [← mul_assoc, ← pow_add, add_comm 2 r]
  exact price_bound hk ht hm hp hpower hj hpool (le_refl _)

def theta (K : ℕ) : ℝ := 1 / root K

theorem grid_limit {r m : ℕ} (hm : 8*(3*r+3) < m)
    {c : ℝ} (hc : 0 ≤ c)
    (M p δ η : ℕ → ℕ → ℝ) (J W : ℕ → ℝ)
    (cost : ∀ K : ℕ, ℕ → (Fin r → Fin K) → ℝ)
    (hd : ∀ᶠ K : ℕ in atTop, Tendsto (δ K) atTop (𝓝 0))
    (he : ∀ᶠ K : ℕ in atTop, Tendsto (η K) atTop (𝓝 0))
    (hraw : ∀ᶠ K : ℕ in atTop, ∀ᶠ n in atTop, p K n ≤
      (c * (theta K^4)^m + 2^(2*m) * (W K * (η K n +
      (exp (((2*m : ℕ) : ℝ)^2 * δ K n) - 1)))) / (theta K/2)^(2*m) + η K n + η K n)
    (hpool : ∀ᶠ K : ℕ in atTop, 0 ≤ J K ∧ J K ≤ (r:ℝ)^2 * (⌈root K^20⌉₊:ℝ))
    (hcell : ∀ᶠ K : ℕ in atTop, ∀ᶠ n in atTop, 0 < M K n ∧ 0 ≤ p K n ∧
      ∀ a, cost K n a ≤ perCell r K (M K n) (p K n) (J K)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ n in atTop,
      (K:ℝ)^2 * (∑ a, cost K n a) ≤ ε * M K n := by
  have hθ : Tendsto theta atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_limit
  have hr : ∀ᶠ K : ℕ in atTop, 1 ≤ root K := root_limit.eventually (eventually_ge_atTop 1)
  have hpow : ∀ᶠ K : ℕ in atTop, theta K^16 = 1/(K:ℝ) := by
    filter_upwards with K
    rw [theta, div_pow, one_pow, root_pow]
  have hp : ∀ᶠ K : ℕ in atTop, ∀ᶠ n in atTop, p K n ≤ (1/(K:ℝ))^(3*r+3) := by
    refine Rates.two_limits (c := c*2^(2*m)+1) hθ hpow ?_
    filter_upwards [hd,he,hr,hraw] with K h1 h2 h3 h4
    have ht : 0 < root K := by linarith
    exact Rates.finite_rate h1 h2 (by positivity)
      ((div_le_one ht).mpr h3) hc (W K) hm h4
  intro ε hε
  filter_upwards [hp, hr, hpool, hcell, eventually_gt_atTop 0,
    (upper_limit r).eventually (gt_mem_nhds hε)] with K hpK ht hJ hb hk hsmall
  filter_upwards [hpK,hb] with n hpn hbn
  refine (grid hk ht hbn.1 hbn.2.1 hpn hJ.1 hJ.2 (cost K n) hbn.2.2).trans ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hsmall.le hbn.1.le

#print axioms grid
#print axioms grid_limit
end Dasef.Corner
