import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two-sided exponential tests imply absolute moments at the same scale.
The argument uses no independence of edges in a graph. -/
noncomputable section
namespace Dasef.Edge
open Finset Real
variable {α β : Type*}

theorem exp_gap (x : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    |Real.exp x - 1| ≤ r * Real.exp (|x| / r) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h))]
    have c := convexOn_exp.2 (Set.mem_univ (x / r)) (Set.mem_univ (0 : ℝ))
      hr.le (sub_nonneg.mpr hr1) (show r + (1 - r) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one,
      mul_div_cancel₀ _ hr.ne'] at c
    linarith
  · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))]
    have h₁ := Real.add_one_le_exp x
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / r)) hr.le
    rw [mul_add, mul_div_cancel₀ _ hr.ne'] at h₂
    linarith

theorem pow_exp_gap (x : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    |Real.exp x - 1| ^ k ≤
      r ^ k * (Real.exp (k * (x / r)) + Real.exp (k * (-x / r))) := by
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (exp_gap x hr hr1) k)
  rw [mul_pow, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem weighted (p U : α → ℝ) (Ω : Finset α) (hp : ∀ i ∈ Ω, 0 ≤ p i)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (k : ℕ)
    (h : ∑ i ∈ Ω, p i * (Real.exp (k * (U i / r)) + Real.exp (k * (-U i / r))) ≤ C) :
    ∑ i ∈ Ω, p i * |Real.exp (U i) - 1| ^ k ≤ r ^ k * C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le _))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pow_exp_gap _ hr hr1 k) (hp _ hi)

theorem product_bound (G : Finset β) (hne : G.Nonempty) (f : β → ℝ) :
    ∏ e ∈ G, f e ≤ ∑ e ∈ G, |f e| ^ G.card := by
  obtain ⟨a, ha, hmax⟩ := G.exists_max_image (fun e => |f e|) hne
  apply le_trans (le_abs_self _)
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _e ∈ G, |f a| := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax
    _ = |f a| ^ G.card := prod_const _
    _ ≤ _ := single_le_sum (f := fun e => |f e| ^ G.card)
      (fun e _ => pow_nonneg (abs_nonneg _) _) ha

theorem graph_bound (G : Finset β) (hne : G.Nonempty) (Ω : Finset α)
    (p : α → ℝ) (hp : ∀ i ∈ Ω, 0 ≤ p i) (f : α → β → ℝ)
    {r C : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    {m : ℕ} (hm : m ≤ G.card)
    (h : ∀ e ∈ G, ∑ i ∈ Ω, p i * |f i e| ^ G.card ≤ r ^ G.card * C) :
    ∑ i ∈ Ω, p i * ∏ e ∈ G, f i e ≤ G.card * (r ^ m * C) := by
  calc
    _ ≤ ∑ i ∈ Ω, p i * ∑ e ∈ G, |f i e| ^ G.card :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (product_bound G hne (f i)) (hp i hi)
    _ = ∑ e ∈ G, ∑ i ∈ Ω, p i * |f i e| ^ G.card := by
        simp only [mul_sum]
        rw [sum_comm]
    _ ≤ ∑ _e ∈ G, r ^ m * C := sum_le_sum fun e he =>
        (h e he).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 hm) hC)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms exp_gap
#print axioms pow_exp_gap
#print axioms weighted
#print axioms product_bound
#print axioms graph_bound
end Dasef.Edge
