import CornerSizes
import Envelopes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact ordinary and special row sizes. The remainder includes the
marker regions and all unused positions. -/
noncomputable section
namespace Dasef.Buffer
open Corner Filter Topology Real Finset

def x (n : ℕ) := (n:ℝ) ^ (1/20:ℝ)
def extra (r B n : ℕ) := n - r*B*blockSize r B n
def rows {I : Type} (r B n : ℕ) : Option I → ℕ
  | none => extra r B n
  | some _ => blockSize r B n

theorem x_limit : Tendsto x atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop

theorem twenty (n : ℕ) : x n ^ 20 = n := by
  rw [x, ← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem ten (n : ℕ) : x n ^ 10 = √(n:ℝ) := by
  rw [x, ← rpow_mul_natCast (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  norm_num

theorem eighteen (n : ℕ) : regionSize n = ⌊x n ^ 18⌋₊ := by
  rw [x, ← rpow_mul_natCast (Nat.cast_nonneg _), regionSize]
  norm_num

theorem fits (r B n : ℕ) : r*B*blockSize r B n ≤ n := by
  refine (Nat.mul_le_mul_left _ (block_upper r B n)).trans ?_
  exact Nat.mul_div_le n (r*B)

theorem full (r B n : ℕ) : extra r B n + r*B*blockSize r B n = n :=
  Nat.sub_add_cancel (fits _ _ _)

theorem sum_rows {I : Type} [Fintype I] {r B n : ℕ}
    (hi : Fintype.card I = r*B) : (∑ b : Option I, rows r B n b) = n := by
  rw [Fintype.sum_option]
  simp only [rows,sum_const,card_univ,hi,smul_eq_mul]
  exact full r B n

theorem extra_bounds {r B : ℕ} (hr : 0 < r) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop,
      x n^18/2 ≤ (extra r B n : ℝ) ∧ (extra r B n : ℝ) ≤ ((r:ℝ)+1)*x n^18 := by
  have hlim := (tendsto_pow_atTop (by decide : 18 ≠ 0)).comp x_limit
  filter_upwards [reserve_small r, hlim.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_ge_atTop ((r*B:ℕ):ℝ))] with n hres h2 hmax
  have hp := partition_size hr hb hres
  have hh := full r B n
  have he : regionSize n ≤ extra r B n := by
    have := Nat.le_mul_of_pos_left (regionSize n) hr
    omega
  have hu : extra r B n ≤ r*regionSize n + r*B := by omega
  rw [eighteen] at he hu
  change 2 ≤ x n^18 at h2
  change ((r*B:ℕ):ℝ) ≤ x n^18 at hmax
  constructor
  · have hf : (⌊x n^18⌋₊ : ℝ) ≤ extra r B n := by exact_mod_cast he
    linarith [Nat.lt_floor_add_one (x n^18)]
  · have h1 : (extra r B n : ℝ) ≤ r*(⌊x n^18⌋₊ : ℝ) + ((r*B:ℕ):ℝ) := by exact_mod_cast hu
    have h2' := Nat.floor_le (show 0 ≤ x n^18 by linarith)
    linarith [mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg (α := ℝ) r)]

#print axioms x_limit
#print axioms twenty
#print axioms ten
#print axioms eighteen
#print axioms fits
#print axioms full
#print axioms sum_rows
#print axioms extra_bounds
end Dasef.Buffer
