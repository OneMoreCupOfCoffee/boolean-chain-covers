import Rates

/-! The two limits must be taken in order. The constants in the vanishing
term may depend arbitrarily on the number of bands. The leading constant
must be independent of it. -/
namespace Dasef.Rates
open Filter Topology Real
noncomputable section

/-- Markov's denominator reserves half the threshold for the residual
marker shifts. The difference in the exponent is still 2m. -/
theorem slack {θ : ℝ} (hθ : 0 < θ) (m : ℕ) (c : ℝ) :
    c * (θ ^ 4) ^ m / (θ / 2) ^ (2*m) = c * 2 ^ (2*m) * θ ^ (2*m) := by
  rw [div_pow, ← pow_mul, show 4*m = 2*m + 2*m by omega, pow_add]
  field_simp

/-- For fixed K, coefficient c is independent of n. Combined with θ^16=1/K,
this applies uniformly if all exceptional probabilities obey one envelope. -/
theorem finite_rate {δ η p : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (he : Tendsto η atTop (𝓝 0)) {θ c : ℝ} (hp : 0 < θ) (hθ : θ ≤ 1) (hc : 0 ≤ c)
    (W : ℝ) {m A : ℕ} (hm : 8*A < m)
    (h : ∀ᶠ n in atTop, p n ≤
      (c * (θ^4)^m + 2^(2*m) * (W * (η n + (exp (((2*m : ℕ) : ℝ)^2 * δ n) - 1)))) /
      (θ/2)^(2*m) + η n + η n) :
    ∀ᶠ n in atTop, p n ≤ (c * 2^(2*m) + 1) * θ * (θ^16)^A := by
  have herr := ((error_limit hd he m W (θ/2) (by positivity)).add he).add he
  simp only [add_zero] at herr
  have hx : θ^(2*m) ≤ θ * (θ^16)^A := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one hp.le hθ (by omega)
  filter_upwards [h, herr.eventually (gt_mem_nhds (show 0 < θ^(2*m) by positivity))]
    with n hn hn'
  rw [add_div, slack hp] at hn
  refine hn.trans (le_trans ?_ (show (c * 2^(2*m)+1) * θ^(2*m) ≤ _ by
    rw [mul_assoc _ θ]
    exact mul_le_mul_of_nonneg_left hx (by positivity)))
  simpa only [add_mul, one_mul, add_assoc] using
    (add_le_add_right (le_of_lt hn') (c * 2^(2*m) * θ^(2*m)))

/-- The outer limit. A uniform leading constant allows any fixed power,
after choosing the moment order. No joint limit in n and K is used. -/
theorem two_limits {p : ℕ → ℕ → ℝ} {θ : ℕ → ℝ} {c : ℝ} {A : ℕ}
    (hθ : Tendsto θ atTop (𝓝 0))
    (hk : ∀ᶠ K in atTop, (θ K)^16 = 1 / (K : ℝ))
    (h : ∀ᶠ K in atTop, ∀ᶠ n in atTop, p K n ≤ c * θ K * ((θ K)^16)^A) :
    ∀ᶠ K in atTop, ∀ᶠ n in atTop, p K n ≤ (1 / (K : ℝ))^A := by
  have ht : Tendsto (fun K => c * θ K) atTop (𝓝 0) := by simpa using hθ.const_mul c
  filter_upwards [h, hk, ht.eventually (gt_mem_nhds zero_lt_one)] with K hK he hsmall
  filter_upwards [hK] with n hn
  rw [he] at hn
  exact hn.trans (mul_le_of_le_one_left (by positivity) (le_of_lt hsmall))

#print axioms slack
#print axioms finite_rate
#print axioms two_limits
end
end Dasef.Rates
