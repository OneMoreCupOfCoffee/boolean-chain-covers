import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct multiplicative lower-tail bound for the seed table.
It needs the mean and range, but no estimate of the variance. -/
namespace Dasef.Seeds
noncomputable section
open Real Finset
variable {S : Type*} [Fintype S]

theorem quadratic {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t^2 := by
  have hq : 0 ≤ 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1/2)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) hq
  nlinarith [pow_nonneg ht 3]

theorem chord {h t x : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hx : 0 ≤ x) (hxh : x ≤ h) :
    exp (-(t / h) * x) ≤ 1 + ((t^2 - t) / h) * x := by
  have h0 := div_nonneg hx hh.le
  have h1 := (div_le_one hh).mpr hxh
  have c := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ (0 : ℝ))
    h0 (sub_nonneg.mpr h1) (show x / h + (1 - x / h) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at c
  rw [show -(t / h) * x = x / h * -t by ring]
  apply le_trans c
  have := mul_le_mul_of_nonneg_left (quadratic ht) h0
  exact (add_le_add_left this (1 - x / h)).trans_eq (by ring)

theorem one_draw (p X : S → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (hm : ∑ a, p a * X a = 1)
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hx : ∀ a, X a ∈ Set.Icc 0 h) :
    (∑ a, p a * exp (-(t / h) * X a)) ≤ exp ((t^2 - t) / h) := by
  calc
    _ ≤ ∑ a, p a * (1 + ((t^2 - t) / h) * X a) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (chord hh ht (hx a).1 (hx a).2) (hp a)
    _ = (t^2 - t) / h + 1 := by
      simp only [mul_add, mul_one, mul_left_comm (p _) ((t^2 - t) / h), sum_add_distrib,
        ← mul_sum, hn, hm]
      ring
    _ ≤ _ := Real.add_one_le_exp _

def mass {d : ℕ} (p : S → ℝ) (a : Fin d → S) : ℝ := ∏ i, p (a i)

/-- Probability that d independent normalized samples undershoot by at least δ. -/
theorem lower (p X : S → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (hm : ∑ a, p a * X a = 1)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hx : ∀ a, X a ∈ Set.Icc 0 h) (d : ℕ) :
    (∑ a : Fin d → S, if (∑ i, X (a i)) ≤ d * (1 - δ) then mass p a else 0) ≤
      exp (-(d : ℝ) * δ ^ 2 / (4 * h)) := by
  classical
  let t := δ / 2
  have ht : 0 ≤ t := div_nonneg hδ (by norm_num)
  let B := exp (-(t / h) * (d * (1 - δ)))
  have hB : 0 < B := Real.exp_pos _
  apply le_of_mul_le_mul_right _ hB
  rw [sum_mul]
  calc
    _ ≤ ∑ a : Fin d → S, ∏ i, (p (a i) * exp (-(t / h) * X (a i))) := by
      refine sum_le_sum fun a _ => ?_
      rw [prod_mul_distrib, ← exp_sum, ← mul_sum]
      split
      next hbad =>
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hbad
            (neg_nonpos.mpr (div_nonneg ht hh.le)))) (prod_nonneg fun i _ => hp _)
      next => rw [zero_mul]; exact mul_nonneg (prod_nonneg fun i _ => hp _) (exp_pos _).le
    _ = (∑ a, p a * exp (-(t / h) * X a)) ^ d := by
      rw [← Fintype.prod_sum (fun _ : Fin d => fun a : S => p a * exp (-(t / h) * X a))]
      simp
    _ ≤ exp ((t ^ 2 - t) / h) ^ d :=
      pow_le_pow_left₀ (sum_nonneg fun a _ => mul_nonneg (hp _) (exp_pos _).le)
        (one_draw p X hp hn hm hh ht hx) _
    _ = _ := by
      unfold B t
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring

#print axioms quadratic
#print axioms chord
#print axioms one_draw
#print axioms lower
end
end Dasef.Seeds
