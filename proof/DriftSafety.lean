import DriftSize
import FibreSafety
import CornerSizes

/-! Uniform safety for the rounded lower corner with equal marker rows. -/
noncomputable section
namespace Dasef.Drift
open Finset Words Corner Real Filter Fibre

def fraction (r : ℕ) : ℝ := 1/(4*((r:ℝ)+1))

theorem fraction_pos (r : ℕ) : 0 < fraction r := by unfold fraction; positivity

theorem cuts {T : ℝ} (hT : 0 < T) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin r,
      let u := ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊
      2 * fraction r ≤ (u:ℝ)/n ∧ (u:ℝ)/n ≤ 1 - 2 * fraction r := by
  filter_upwards [space (K := 1) zero_lt_one hT zero_lt_one r,
    eventually_gt_atTop (0:ℕ)] with n h hn j
  obtain ⟨hv,_,hd,_⟩ := h
  let μ := (n:ℝ)/(r+1)
  let v := √(n:ℝ)
  have hz : 2*(T+1)*v ≤ μ :=
    (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (r*1))) (sqrt_nonneg _)).trans hd
  have hp : 0 ≤ μ := by unfold μ; positivity
  have hv' : 0 ≤ v := sqrt_nonneg _
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hμ : ((r:ℝ)+1)*μ = n := by unfold μ; field_simp
  have hj : (j.val:ℝ)+1 ≤ r := by exact_mod_cast j.isLt
  have h₁ := mul_le_mul_of_nonneg_right hj hp
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hp
  have h₃ : 0 ≤ ((j.val:ℝ)+1)*μ - T*v := by
    linarith [mul_nonneg hT.le hv']
  have he : 2 * fraction r * n = μ/2 := by unfold fraction μ; field_simp; ring
  change 1 ≤ v at hv
  dsimp only
  rw [le_div_iff₀ hn',div_le_iff₀ hn',sub_mul,he]
  constructor
  · change μ/2 ≤ (⌊((j.val:ℝ)+1)*μ - T*v⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one (((j.val:ℝ)+1)*μ - T*v)]
  · change (⌊((j.val:ℝ)+1)*μ - T*v⌋₊:ℝ) ≤ _
    linarith [Nat.floor_le h₃, mul_nonneg hT.le hv']

theorem safety {T : ℝ} (hT : 0 < T) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Option (Fin r) → ℕ), (∑ i, s i = n) →
      (∀ j, s (some j) = regionSize n) →
      ∀ start : Letter r → ℕ, (∑ c, start c = n) →
      (∀ j, initial start j = ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊) →
      Safety s start (1 / fraction r) (fraction r) (buffer s (fraction r)) := by
  have hγ := fraction_pos r
  have hγ1 : fraction r ≤ 1 := by
    unfold fraction
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℝ) r)]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(9/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [cuts hT r, eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop (8 / fraction r + 1))] with n h hn hh s hs he m hm ha
  apply safety_of_fraction s m (hm.trans hs.symm) hγ hγ1
  · intro j
    rw [he,mul_comm,← div_le_iff₀ hγ,regionSize]
    linarith [Nat.lt_floor_add_one ((n:ℝ)^(9/10:ℝ))]
  · rwa [hs]
  · intro j
    rw [ha,hs]
    exact h j

#print axioms fraction_pos
#print axioms cuts
#print axioms safety
end Dasef.Drift
