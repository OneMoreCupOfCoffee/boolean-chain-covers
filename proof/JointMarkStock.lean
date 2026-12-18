import JointMarkCapacity

/-! A uniform two-hit estimate over all starting plans, fixed histories,
offsets and schedules with this physical region layout. -/
noncomputable section
namespace Dasef.Joint
open Finset Corner Words Layout Realization Drift Stamp Gross
open scoped Classical
variable {r K n N : ℕ} {T ε : ℝ} [NeZero (modulus r K n)]

theorem cost_pair_stock (p : Prepared r K n T ε) (hp : stock p)
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)
    (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (ω : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r N) (s : Index r K → Fin N)
    (H : Fin r → Fin K → Decode.Alphabet r K n)
    (x : Word n r) (u : Fin r → Fin K) (m : Fin r → ℕ) (y : Word n r)
    (hreg : d.region = p.s.reg) (hx : x ∉ exceptions p.s)
    (j : Fin r) (hj : t j < u j) :
    pairCost d t w l ω s H x u m y ≤ coefficient r K n * cost d t w l ω s H x := by
  by_cases he : Compatible d x
  · have hs : 0 < scale n := lt_of_lt_of_le (by positivity) p.ready.scale_ok
    exact cost_pair_band d t w l ω s H x u m y j hj
      (show 0 < 9/10 * (scale n ^ 3 / ((r:ℝ) + 1)) by positivity)
      (fun a => capacity p hp d x hreg hx he (j,a))
  · have hz : pairCost d t w l ω s H x u m y = 0 := by
      apply sum_eq_zero
      intro q _
      exact ite_eq_right fun hh => he hh.1.fits
    rw [hz]
    exact mul_nonneg (coefficient_nonneg _ _ _) (cost_nonneg _ _ _ _ _ _ _ _)

#print axioms cost_pair_stock
end Dasef.Joint
