import BufferBudget
import SpeedBase
import CornerGrid

/-! The physical word bound has a coefficient independent of K and
errors that vanish at each fixed K. The order of limits matters. -/
noncomputable section
namespace Dasef.Envelope
open Filter Topology Real Finset Corner

def reps (m : ℕ) := (univ : Finset (Fin (2*m)))
def c (r m : ℕ) (T : ℝ) :=
  Moments.cost (reps m) * Combine.cap (reps m) (Speed.C r T) (Speed.V r T)
def W (r m : ℕ) (T : ℝ) (K : ℕ) :=
  exp ((((2*m:ℕ):ℝ)*(((r*buckets K:ℕ):ℝ)*Speed.A r K T ^ 2+1))^2)
def bound (r m : ℕ) (T : ℝ) (K n : ℕ) :=
  (c r m T * (theta K^4)^m + 2^(2*m) * (W r m T K * (Buffer.eta r n +
    (exp (((2*m:ℕ):ℝ)^2 * Buffer.delta r (buckets K) T n) - 1)))) /
    (theta K/2)^(2*m) + Buffer.eta r n + Buffer.eta r n

theorem c_nonneg (r m : ℕ) (T : ℝ) : 0 ≤ c r m T := by
  unfold c Moments.cost Combine.cap
  exact mul_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)

theorem rate (r : ℕ) (T : ℝ) {m a : ℕ} (hm : 8*a < m) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, bound r m T K n ≤ (1/(K:ℝ))^a := by
  have hθ : Tendsto theta atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_limit
  have hpow : ∀ᶠ K : ℕ in atTop, theta K^16 = 1/(K:ℝ) := by
    filter_upwards with K
    rw [theta, div_pow, one_pow, root_pow]
  refine Rates.two_limits (c := c r m T*2^(2*m)+1) hθ hpow ?_
  filter_upwards [Speed.eventually_large r] with K h
  have ht : 0 < root K := lt_of_lt_of_le zero_lt_one h.ht
  obtain ⟨h₁,h₂⟩ := Buffer.error_limit r (buckets K) T
  exact Rates.finite_rate h₁ h₂ (by positivity) ((div_le_one ht).mpr h.ht)
    (c_nonneg r m T) (W r m T K) hm (Eventually.of_forall fun _ => le_rfl)

#print axioms c_nonneg
#print axioms rate
end Dasef.Envelope
