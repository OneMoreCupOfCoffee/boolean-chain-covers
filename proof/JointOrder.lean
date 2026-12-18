import ChainPrefix
import TargetPick
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Jointly sample the chains, their two endpoints and compatible
orders of the free sites. No requested tile enters the weights. -/
noncomputable section
namespace Dasef.Joint
open Finset Chains Designation Dasef.Path
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (P : I → Block)

abbrev Picks (P : I → Block) := ∀ i, Pick (P i)
abbrev Orders (P : I → Block) := ∀ i, Equiv.Perm (Fin (P i).f)
abbrev Completion (P : I → Block) := Picks P × Orders P

def weight (z : Completion P) : ℝ :=
  ∏ i, orderChance (P i) (z.1 i) (z.2 i)

omit [DecidableEq I] in
theorem weight_nonneg (z : Completion P) : 0 ≤ weight P z :=
  prod_nonneg fun _ _ => mul_nonneg (chance_nonneg _ _) (Block.point_nonneg _ _)

theorem weight_marginal (s : Picks P) :
    ∑ u : Orders P, weight P (s,u) = joint P s := by
  unfold weight joint
  dsimp only
  rw [← Fintype.prod_sum (fun i => orderChance (P i) (s i))]
  simp only [order_marginal]

theorem weight_total : ∑ z, weight P z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight_marginal,joint_total]

theorem weighted (f : Picks P → ℝ) :
    ∑ z, weight P z * f z.1 = ∑ s, joint P s * f s := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,weight_marginal]

omit [DecidableEq I] in
theorem support (z : Completion P) (h : 0 < weight P z) (i : I) :
    initial (z.2 i) (P i).k = (z.1 i).2.1 ∧
    initial (z.2 i) ((P i).k + (P i).w) = (z.1 i).2.2 ∧
    ∀ X ∈ piece (P i) (z.1 i).1, initial (z.2 i) X.card = X := by
  apply order_support
  have hn : 0 ≤ orderChance (P i) (z.1 i) (z.2 i) :=
    mul_nonneg (chance_nonneg _ _) (Block.point_nonneg _ _)
  exact lt_of_le_of_ne hn fun hh => h.ne' (prod_eq_zero (mem_univ i) hh.symm)

#print axioms weight_nonneg
#print axioms weight_marginal
#print axioms weight_total
#print axioms weighted
#print axioms support
end Dasef.Joint
