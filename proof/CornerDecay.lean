import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform outer bound for all cells. Powers are left in terms of the
actual integer K. The rounded group count is bounded by 2 K². -/
noncomputable section
namespace Dasef.Corner
open Filter Topology Real Finset

def root (K : ℕ) := (K:ℝ)^(1/16:ℝ)

theorem root_pow (K : ℕ) : root K ^ 16 = (K:ℝ) := by
  unfold root
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root_limit : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop

theorem rounded_groups (K : ℕ) (h : 1 ≤ root K) :
    (⌈root K ^ 20⌉₊:ℝ) ≤ 2*(K:ℝ)^2 := by
  have he : (K:ℝ)^2 = root K ^ 32 := by rw [← root_pow K, ← pow_mul]
  rw [he]
  have hx : 0 < root K := by linarith
  have hh : root K^20 ≤ root K^32 := pow_le_pow_right₀ h (by decide)
  linarith [one_le_pow₀ (n := 20) h,Nat.ceil_lt_add_one (show 0 ≤ root K^20 by positivity)]

theorem tail_limit (a : ℕ) :
    Tendsto (fun K : ℕ => (K:ℝ)^a * exp (-(root K^8/56))) atTop (𝓝 0) := by
  have hz := (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp root_limit
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2*a:ℕ)) (1/56)
      (by norm_num)).comp hz).congr' ?_
  filter_upwards with K
  simp only [Function.comp_apply, Real.rpow_natCast]
  rw [pow_mul, ← pow_mul (root K) 8 2, show 8*2 = 16 by decide, root_pow K]
  congr 2
  ring

def upper (r K : ℕ) :=
  2 * ((2:ℝ)^r / K + (2:ℝ)^r * (4*(r:ℝ)^2) *
    ((K:ℝ)^(r+4) * exp (-(root K^8/56))))

theorem upper_limit (r : ℕ) : Tendsto (upper r) atTop (𝓝 0) := by
  have hl : Tendsto (fun K : ℕ => (2:ℝ)^r / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold upper
  simpa using (hl.add ((tail_limit (r+4)).const_mul
    ((2:ℝ)^r * (4*(r:ℝ)^2)))).const_mul 2

/-- After a union over B^r tuples at the low corner, and 2^r corners
with r²B block and cut tests each, the normalized price still decays. -/
theorem price_bound {K r : ℕ} (hk : 0 < K) (ht : 1 ≤ root K)
    {M p J cost : ℝ} (hm : 0 < M) (hp : 0 ≤ p)
    (hpower : p ≤ (1/(K:ℝ))^(3*r+3))
    (hj : 0 ≤ J) (hpool : J ≤ (r:ℝ)^2 * (⌈root K^20⌉₊:ℝ))
    (hc : cost ≤ (1+1/root K) * ((⌈root K^20⌉₊:ℝ)^r * (M*p) +
      2^r * (M * (2*J*exp (-(root K^8/56)))))) :
    (K:ℝ)^(r+2) * cost ≤ M * upper r K := by
  have hx : 0 < root K := by linarith
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr hk
  have hB := rounded_groups K ht
  have hJ := hpool.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  have hθ : 1 + 1/root K ≤ 2 := by linarith [(div_le_one hx).mpr ht]
  have hlow : (K:ℝ)^(r+2) * ((2*(K:ℝ)^2)^r * (M*(1/(K:ℝ))^(3*r+3))) =
      M*(2^r/K) := by
    rw [mul_pow, ← pow_mul, div_pow, one_pow, pow_add _ (3*r), pow_add _ r 2,
      mul_comm 3 r, mul_comm 2 r, pow_mul, pow_mul]
    field_simp
  have hcur : (K:ℝ)^(r+2) * (2^r * (M * (2*((r:ℝ)^2 * (2*(K:ℝ)^2)) *
      exp (-(root K^8/56))))) =
      M*(2^r * (4*(r:ℝ)^2) * ((K:ℝ)^(r+4)*exp (-(root K^8/56)))) := by
    rw [pow_add _ r 2, pow_add _ r 4]
    ring
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ (K:ℝ)^(r+2) by positivity)).trans ?_
  calc
    _ ≤ (K:ℝ)^(r+2) * (2 * ((2*(K:ℝ)^2)^r * (M*(1/(K:ℝ))^(3*r+3)) +
      2^r * (M * (2*((r:ℝ)^2 * (2*(K:ℝ)^2))*exp (-(root K^8/56)))))) := by gcongr
    _ = _ := by rw [mul_left_comm, mul_add, hlow, hcur, upper]; ring

#print axioms root_pow
#print axioms root_limit
#print axioms rounded_groups
#print axioms tail_limit
#print axioms upper_limit
#print axioms price_bound
end Dasef.Corner
