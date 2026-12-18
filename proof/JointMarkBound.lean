import JointMarkSite
import JointMarkPair
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Apply the one-residue bound at one distinguished coordinate. No ordering
is required at other coordinates. Both targets are tested on the same set
of independent physical permutations. -/
noncomputable section
namespace Dasef.JointMark
open Finset
variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem pair_eq (f : Z → ℕ) (X A B : ∀ z, Finset (Fin (f z))) (u v w t : Z → ℕ) :
    pair f X A B u v w t = ∏ z, joint (X z) (A z) (B z) (u z) (v z) (w z) (t z) := by
  let G := fun z (π : Order (f z)) =>
    if ((X z).card + (u z+v z) ≤ f z ∧ state (X z) π (u z) = A z) ∧
      ((X z).card + (w z+t z) ≤ f z ∧ state (X z) π (w z) = B z) then weight π else 0
  change _ = ∏ z, ∑ π, G z π
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ => ?_
  split
  next h =>
    exact prod_congr rfl fun z _ => (ite_eq_left (And.intro (h.1 z) (h.2 z))).symm
  next h =>
    have hn : ¬ ∀ z, ((X z).card + (u z+v z) ≤ f z ∧ state (X z) (ω z) (u z) = A z) ∧
        ((X z).card + (w z+t z) ≤ f z ∧ state (X z) (ω z) (w z) = B z) :=
      fun hs => h ⟨fun z => (hs z).1,fun z => (hs z).2⟩
    obtain ⟨z,hz⟩ := not_forall.mp hn
    exact (prod_eq_zero (mem_univ z) (ite_eq_right hz : G z (ω z) = 0)).symm

theorem marginal_prod (f : Z → ℕ) (X A : ∀ z, Finset (Fin (f z))) (u v : Z → ℕ) :
    probability f X A u v = ∏ z, marginal (X z) (A z) (u z) (v z) := by
  rw [probability_eq]
  exact prod_congr rfl fun z _ => (law (X z) (A z) (u z) (v z)).symm

theorem pair_le (f : Z → ℕ) (X A B : ∀ z, Finset (Fin (f z))) (u v w t : Z → ℕ)
    (z : Z) (hu : u z < w z) :
    pair f X A B u v w t ≤
      ((w z - u z : ℕ) : ℝ) / ((f z - (A z).card : ℕ) : ℝ) * probability f X A u v := by
  rw [pair_eq,marginal_prod,← mul_prod_erase univ _ (mem_univ z),
    ← mul_prod_erase univ (fun i => marginal (X i) (A i) (u i) (v i)) (mem_univ z),
    ← mul_assoc]
  refine mul_le_mul (joint_le _ _ _ _ _ _ _ hu) ?_ ?_ ?_
  · exact prod_le_prod₀ (fun _ _ => joint_nonneg _ _ _ _ _ _ _)
      (fun _ _ => joint_marginal _ _ _ _ _ _ _)
  · exact prod_nonneg fun _ _ => joint_nonneg _ _ _ _ _ _ _
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (marginal_nonneg _ _ _ _)

#print axioms pair_eq
#print axioms marginal_prod
#print axioms pair_le
end Dasef.JointMark
