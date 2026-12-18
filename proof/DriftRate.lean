import DriftReserve
import FibreSafety

/-! Explicit vanishing envelopes uniform in the alphabet size. -/
noncomputable section
namespace Dasef.Drift
open Filter Topology Real Corner Fibre

def envelope (D : ℝ) (r : ℕ) (c : ℝ) (n : ℕ) :=
  (2*D*scale n^12)^r * exp (-c*scale n)

theorem envelope_limit (D : ℝ) (r : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (envelope D r c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((12*r:ℕ):ℝ) c hc).comp scale_limit
  have h' := h.const_mul ((2*D)^r)
  unfold envelope
  simpa only [Function.comp_def, Real.rpow_natCast, mul_zero, mul_pow,
    ← pow_mul, mul_assoc] using h'

def cost (C D : ℝ) (n : ℕ) :=
  1/scale n + 2*envelope D 2 (1/(8*(4*(C+1)+3))) n

def charge (r : ℕ) (γ D : ℝ) (n : ℕ) :=
  (r:ℝ)*2*envelope D r (γ^2/56) n

def overhead (r : ℕ) (C γ D : ℝ) (n : ℕ) :=
  (1 + cost C D n)^r + charge r γ D n

theorem cost_limit {C : ℝ} (hC : 0 < C) (D : ℝ) : Tendsto (cost C D) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 1/scale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_limit
  unfold cost
  simpa only [mul_zero, add_zero] using h.add
    ((envelope_limit D 2 (c := 1/(8*(4*(C+1)+3))) (by positivity)).const_mul 2)

theorem charge_limit (r : ℕ) {γ : ℝ} (hγ : 0 < γ) (D : ℝ) :
    Tendsto (charge r γ D) atTop (𝓝 0) := by
  unfold charge
  simpa only [mul_zero] using
    (envelope_limit D r (c := γ^2/56) (by positivity)).const_mul ((r:ℝ)*2)

theorem overhead_limit (r : ℕ) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (D : ℝ) :
    Tendsto (overhead r C γ D) atTop (𝓝 1) := by
  unfold overhead
  simpa only [add_zero, one_pow] using
    (((cost_limit hC D).const_add 1).pow r).add (charge_limit r hγ D)

theorem hash_bound {C D M : ℝ} {n : ℕ} (hx : 0 < 1/scale n)
    (hM : 0 ≤ M) (hm : M ≤ 2*D*scale n^12) :
    1/scale n + M * err M C (1/scale n) (scale n^3) ≤ cost C D n := by
  have hp := one_div_pos.mp hx
  unfold cost envelope err
  rw [show (1/scale n)^2*scale n^3 = scale n by field_simp,
    show -(scale n/(8*(4*(C+1)+3))) = -(1/(8*(4*(C+1)+3)))*scale n by ring]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hm 2)
    (exp_pos (-(1/(8*(4*(C+1)+3)))*scale n)).le
  linarith

theorem tail_bound {r n : ℕ} (s : Option (Fin r) → ℕ)
    (he : ∀ j, s (some j) = regionSize n) (γ : ℝ)
    {D M : ℝ} (hx : scale n ≤ (regionSize n:ℝ))
    (hM : 0 ≤ M) (hm : M ≤ 2*D*scale n^12) :
    M^r * tails s γ ≤ charge r γ D n := by
  unfold tails charge envelope
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ht : exp (-(γ^2 * (regionSize n:ℝ) / 56)) ≤ exp (-(γ^2/56)*scale n) := by
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg γ)]
  have hp := pow_le_pow_left₀ hM hm r
  have ha := mul_le_mul hp ht (exp_pos _).le (pow_nonneg (hM.trans hm) r)
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) r)]

#print axioms envelope_limit
#print axioms cost_limit
#print axioms charge_limit
#print axioms overhead_limit
#print axioms hash_bound
#print axioms tail_bound
end Dasef.Drift
