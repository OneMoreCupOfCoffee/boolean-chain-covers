import CornerGrid
import CornerReady

/-! Scalar room for all paths of at most rK unit transfers. The
threshold in n is allowed to depend on K and the target deficit. -/
noncomputable section
namespace Dasef.Drift
open Finset Real Filter Corner

def radius (r K : ℕ) (T : ℝ) := 2*(T+1) + ↑(r*K : ℕ)

theorem space {K : ℕ} {T ε : ℝ} (hK : 0 < K) (hT : 0 < T) (hε : 0 < ε) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let v := √(n:ℝ)
      let μ := (n:ℝ)/(r+1)
      let D := radius r K T
      1 ≤ v ∧ 1 ≤ Corner.length T K n ∧ D * v ≤ μ ∧
        ↑(r*K : ℕ) * (2 * (D * v) + 1) ≤ ε * μ := by
  let q := (r:ℝ)+1
  let D := radius r K T
  let N := ((r*K : ℕ) : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs.eventually (eventually_ge_atTop 1),
    hs.eventually (eventually_ge_atTop ((K:ℝ)/(2*T))),
    hs.eventually (eventually_ge_atTop (D*q)),
    hs.eventually (eventually_ge_atTop (N*(2*D+1)*q/ε))]
    with n hv hh hd hg
  let v := √(n:ℝ)
  change 1 ≤ v at hv
  change (K:ℝ)/(2*T) ≤ v at hh
  change D*q ≤ v at hd
  change N*(2*D+1)*q/ε ≤ v at hg
  have hn : v^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hv' : 0 < v := by linarith
  refine ⟨hv,?_,?_,?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (Nat.cast_pos.mpr hK), one_mul, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2*T)).mp hh
  · change D*v ≤ (n:ℝ)/q
    rw [le_div_iff₀ hq, ← hn]
    linarith [mul_le_mul_of_nonneg_right hd hv'.le]
  · change N*(2*(D*v)+1) ≤ ε*((n:ℝ)/q)
    have hg' := (div_le_iff₀ hε).mp hg
    calc
      _ ≤ N*((2*D+1)*v) := mul_le_mul_of_nonneg_left (by linarith) hN
      _ ≤ ε*((n:ℝ)/q) := by
        rw [← mul_div_assoc, le_div_iff₀ hq, ← hn]
        linarith [mul_le_mul_of_nonneg_right hg' hv'.le]

theorem positive {K : ℕ} (hK : 0 < K) : 0 < theta K/2 := by
  unfold theta root
  positivity

#print axioms space
#print axioms positive
end Dasef.Drift
