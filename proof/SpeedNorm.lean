import SpeedBase
import SpeedCoordinates

/-! Control all normalized elementary moves and the common projected
displacement by constants depending only on r,T. -/
noncomputable section
namespace Dasef.Speed
open Corner Words Geometry Finset Real Projection
open scoped Classical
variable {r K n : ℕ} {T : ℝ}

theorem energy_sum {v : Letter r → ℤ} {h : ℝ} (hv : ∀ c, |(v c : ℝ)| ≤ h) :
    ∑ c, (v c : ℝ)^2 ≤ ((r:ℝ)+1)*h^2 := by
  calc
    _ ≤ ∑ _ : Letter r, h^2 := by
      refine sum_le_sum fun c _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv c) _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem move_constant (hr : 0 < r) (hT : 0 ≤ T) (hn : 0 < n) (hl : Large r K)
    (j : Fin r) :
    ‖encode (L r K n) (Mix.delta (length T K n - 1) j)‖ ≤ A r K T := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < root K := lt_of_lt_of_le zero_lt_one hl.ht
  have hB : 0 < buckets K := bucket_pos hl
  have hceil : (buckets K : ℝ) ≤ 2*(root K)^20 := by
    have h1 := one_le_pow₀ (n:=20) hl.ht
    unfold buckets
    linarith [Nat.ceil_lt_add_one (show 0 ≤ root K ^ 20 by positivity)]
  have hL := positive hr hn hl
  have he := energy_sum (v := Mix.delta (length T K n - 1) j)
    (fun c => (delta_abs j c).trans (width_bound hT))
  apply le_of_sq_le_sq _ (by unfold A H; positivity)
  rw [norm_encode_sq hL]
  refine (div_le_div_of_nonneg_right he hL.le).trans ?_
  have hA : (A r K T)^2 = 8*(r:ℝ)*((r:ℝ)+1)^2*T^2 / (root K)^12 := by
    unfold A H
    rw [div_pow,Real.sq_sqrt (by positivity), ← pow_mul]
  rw [hA]
  conv_lhs =>
    unfold L
    rw [div_div_eq_mul_div, ← root_pow K]
  calc
    _ ≤ ((r:ℝ)+1)*(2*T*√(n:ℝ) / root K^16)^2 *
          ((r:ℝ)*(2*root K^20)*((r:ℝ)+1))/n := by gcongr
    _ = _ := by
      rw [div_pow,mul_pow (_*T),Real.sq_sqrt hn'.le]
      field_simp
      ring

theorem shift_constant (hr : 0 < r) (hT : 0 ≤ T) (hn : 0 < n) (hl : Large r K)
    (g : Fin r → Corner.Group K) (t : Fin r → Fin K) :
    ‖displacement (Block (Pinned.Free (ids g)) (Set.range g) (Fin r)) (L r K n)
        (Mix.total t (length T K n - 1))‖^2 ≤ U r T := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL := positive hr hn hl
  have hB := bucket_pos hl
  rw [norm_displacement_sq hL, card g, Nat.cast_mul]
  refine (div_le_div_of_nonneg_right
    (energy_sum (total_coordinate t hT hl.hk)) (by positivity)).trans_eq ?_
  unfold L U
  rw [mul_pow (_*T),Real.sq_sqrt hn'.le]
  field_simp

theorem overlap (hr : 0 < r) (hT : 0 ≤ T) (hn : 0 < n) (hl : Large r K)
    (g : Fin r → Corner.Group K) (t : Fin r → Fin K) :
    |‖displacement (Block (Pinned.Free (ids g)) (Set.range g) (Fin r)) (L r K n)
        (Mix.total t (length T K n - 1))‖^2 *
      Fintype.card (Set.range g) / Fintype.card (Pinned.Free (ids g))| ≤
      C r T * (theta K)^4 :=
  Rates.mean hl.ht (Nat.cast_nonneg _) (sq_nonneg _)
    (shift_constant hr hT hn hl g t) (Nat.cast_le.mpr (class_count g)) (free_lower hl g)

theorem spread (hl : Large r K) (g : Fin r → Corner.Group K) (t : Fin r → Fin K) :
    (Fintype.card (Layout.Schedule.FreeSlot (Mix.now (classes g) (onto g) t)) : ℝ) *
      (4 * Fintype.card (Fin r) * (A r K T)^2)^2 ≤ V r T * ((theta K)^4)^2 := by
  have ht : 0 < root K := lt_of_lt_of_le zero_lt_one hl.ht
  rw [Fintype.card_fin]
  exact Rates.variance ht (Nat.cast_nonneg _) (slot_count g t)
    (show 0 ≤ A r K T by unfold A H; positivity) (H := H r T) le_rfl

#print axioms energy_sum
#print axioms move_constant
#print axioms shift_constant
#print axioms overlap
#print axioms spread
end Dasef.Speed
