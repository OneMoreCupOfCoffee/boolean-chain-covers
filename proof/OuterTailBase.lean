import Sample
import FibrePhysical
import Balance
import Mathlib.Analysis.Real.Sqrt

/-! Exterior words measured by displacement of any cumulative rank. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words
open scoped Classical

def tail (r n : ℕ) (U : ℝ) := univ.filter fun x : Word n r =>
  ∃ j : Fin r, U * Real.sqrt n <
    |(Fibre.initial (Layers.tally x) j : ℝ) - ((j.val+1:ℝ)*((n:ℝ)/(r+1)))|

variable {r n : ℕ} {U : ℝ}

theorem mem_tail (x : Word n r) : x ∈ tail r n U ↔
    ∃ j : Fin r, U * Real.sqrt n <
      |(Fibre.initial (Layers.tally x) j : ℝ) - ((j.val+1:ℝ)*((n:ℝ)/(r+1)))| := by
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem inside (x : Word n r) (h : x ∉ tail r n U) (j : Fin r) :
    |(Fibre.initial (Layers.tally x) j : ℝ) - ((j.val+1:ℝ)*((n:ℝ)/(r+1)))| ≤ U * Real.sqrt n :=
  le_of_not_gt fun hj => h ((mem_tail x).mpr ⟨j,hj⟩)

#print axioms mem_tail
#print axioms inside
end Dasef.Outer
