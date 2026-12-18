import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! The marker reserve and the ordinary blocks use natural floor and
division. At fixed r and B the unused remainder is less than rB. -/
noncomputable section
namespace Dasef.Corner
open Filter Real

def regionSize (n : ℕ) := ⌊(n : ℝ) ^ (9/10 : ℝ)⌋₊

def blockSize (r B n : ℕ) := (n - r * regionSize n) / (r * B)

theorem reserve_small (a : ℕ) : ∀ᶠ n in atTop, a * regionSize n ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (a : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with n ha hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (1/10 : ℝ) * (n : ℝ) ^ (9/10 : ℝ) :=
      mul_le_mul ha (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ = n := by rw [← Real.rpow_add hn']; norm_num

theorem partition_size {r B n : ℕ} (hr : 0 < r) (hB : 0 < B)
    (h : r * regionSize n ≤ n) :
    let used := r * regionSize n + r * B * blockSize r B n
    used ≤ n ∧ n < used + r * B := by
  intro used
  have hmod := Nat.mod_lt (n - r * regionSize n) (Nat.mul_pos hr hB)
  have he := Nat.mod_add_div (n - r * regionSize n) (r * B)
  unfold used blockSize
  omega

theorem block_upper (r B n : ℕ) : blockSize r B n ≤ n / (r * B) :=
  Nat.div_le_div_right (Nat.sub_le _ _)

theorem block_bounds {r B : ℕ} (hr : 0 < r) (hB : 0 < B) :
    ∀ᶠ n in atTop, n ≤ 2 * r * B * blockSize r B n ∧
      blockSize r B n ≤ n / (r * B) := by
  filter_upwards [reserve_small (4*r), eventually_ge_atTop (4 * (r*B))] with n h hn
  rw [mul_assoc] at h
  have hused := (partition_size (n := n) hr hB (by omega)).2
  refine ⟨?_, block_upper _ _ _⟩
  rw [mul_assoc 2 r B, mul_assoc 2]
  omega

theorem block_tendsto {r B : ℕ} (hr : 0 < r) (hB : 0 < B) :
    Tendsto (blockSize r B) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [block_bounds hr hB, eventually_ge_atTop (2 * r * B * a)] with n h hn
  exact Nat.le_of_mul_le_mul_left (hn.trans h.1) (by positivity)

#print axioms reserve_small
#print axioms partition_size
#print axioms block_upper
#print axioms block_bounds
#print axioms block_tendsto
end Dasef.Corner
