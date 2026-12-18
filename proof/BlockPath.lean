import Designation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! A complete draw chooses every chain, lower endpoint and upper endpoint.
All choices at a block are made from the corresponding uniform laws. -/
noncomputable section
namespace Dasef.Path
open Finset Designation Designation.Block

theorem point_draw {X : Type} [DecidableEq X] [Fintype X] (s : Finset X) (f : X → ℝ) :
    (∑ x, point s x * f x) = draw s f := by
  simp only [point, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← mul_sum, one_div, draw, div_eq_mul_inv, mul_comm]

abbrev Pick (p : Block) := Fin p.c × Finset (Fin p.f) × Finset (Fin p.f)

def chance (p : Block) (t : Pick p) :=
  point univ t.1 * (point (p.lows t.1) t.2.1 * point (p.highs t.1) t.2.2)

theorem chance_nonneg (p : Block) (t : Pick p) : 0 ≤ chance p t :=
  mul_nonneg (point_nonneg _ _) (mul_nonneg (point_nonneg _ _) (point_nonneg _ _))

theorem pick_draw (p : Block) (f : Pick p → ℝ) :
    (∑ t, chance p t * f t) =
      draw univ fun d => draw (p.lows d) fun L => draw (p.highs d) fun U => f (d,L,U) := by
  simp only [chance, Fintype.sum_prod_type, mul_assoc, ← mul_sum, point_draw]

theorem total (p : Block) : ∑ t, chance p t = 1 := by
  have h := pick_draw p (fun _ => 1)
  have hp : (univ : Finset (Fin p.c)).Nonempty := ⟨p.owner ∅,mem_univ _⟩
  simpa only [mul_one, draw_const (p.highs_nonempty _), draw_const (p.lows_nonempty _),
    draw_const hp] using h

variable {I : Type} [Fintype I] [DecidableEq I] (p : I → Block)

def joint (t : ∀ i, Pick (p i)) := ∏ i, chance (p i) (t i)

theorem joint_total : ∑ t, joint p t = 1 := by
  unfold joint
  rw [← Fintype.prod_sum (fun i => chance (p i))]
  simp [total]

/-- The initial subset is only used for a count test. Once accepted, the
endpoints are not conditioned on containing any of its elements. -/
def mainDraw (Y : BlockState p) : ℝ :=
  if ∀ i, (Y i).card = (p i).k then
    ∑ t, joint p t * ∏ i, (p i).hit (t i).1 (t i).2.1 (t i).2.2
  else 0

theorem main_law (Y : BlockState p) : mainDraw p Y = ∏ i, (p i).mass (Y i) := by
  unfold mainDraw
  split
  next h =>
    simp only [joint, ← prod_mul_distrib]
    let f := fun i (t : Pick (p i)) => chance (p i) t * (p i).hit t.1 t.2.1 t.2.2
    rw [← Fintype.prod_sum f]
    refine prod_congr rfl fun i _ => ?_
    rw [Block.mass, ite_eq_left (h i)]
    exact pick_draw (p i) (fun t => (p i).hit t.1 t.2.1 t.2.2)
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [Block.mass, hi])).symm

#print axioms point_draw
#print axioms chance_nonneg
#print axioms pick_draw
#print axioms total
#print axioms joint_total
#print axioms main_law
end Dasef.Path
