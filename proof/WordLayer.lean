import Compression
import WordMarks

/-! Exact probability in the full rank and hash fibre. -/
noncomputable section
namespace Dasef.Words.Atlas
open Finset Designation
open scoped Classical
variable {Z I Ω F A : Type} {r : ℕ} {m : Z → Marker} {p : I → Block}
  [Fintype Ω] [Fintype Z] [Fintype I] [DecidableEq Z] [DecidableEq I]
  [Fintype F] [AddCommGroup A]
  (a : Atlas Ω F r A m p) (initial : Data r A)

def starting : Finset (Ω → Letter r) :=
  univ.filter fun u => a.observe u = initial

def compressed : Layer Z I :=
  (a.model initial).layer (a.missed (a.starting initial)).card

/-- Computed on the full uniform layer of words without discarding failures. -/
def incidence : ℝ := draw (a.starting initial) a.kernel

omit [DecidableEq Z] [DecidableEq I] in
theorem pack_mem (X : MarkerState m) (Y : BlockState p) :
    a.pack (X,Y) ∈ a.starting initial ↔
      (a.compressed initial).allowed (fun z => (X z).card) (fun i => (Y i).card) := by
  simp only [starting, mem_filter, mem_univ, true_and, a.observe_pack initial]
  rfl

theorem full_denominator :
    (a.starting initial).card = initialCount m p (a.compressed initial) := by
  rw [a.count_partition]
  unfold initialCount
  congr 1
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  simp only [a.pack_mem initial]

theorem compress_incidence :
    a.incidence initial = probability m p (a.compressed initial) := by
  unfold incidence draw probability
  rw [a.kernel_sum, a.full_denominator, one_div, div_eq_mul_inv, mul_comm]
  congr 1
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  simp only [a.pack_mem initial]

/-- The input identity concerns ranks and residues of a completed target.
It implies that the full layer is nonempty and gives an explicit answer. -/
theorem full_formula (hu : ∀ z, (m z).u ≤ (m z).a)
    (hv : ∀ z, (m z).v ≤ (m z).b)
    (ht : (a.model initial).total (fun z => (m z).a) (fun i => (p i).k + (p i).earlierSteps) =
      initial + Constraints.shift m p (a.model initial)) :
    (a.starting initial).Nonempty ∧ a.incidence initial =
      (1 / ((a.starting initial).card : ℝ)) * (∏ z, (m z).ratio) *
      (∏ i, (p i).starts) * ∏ i, (p i).factor := by
  have ha : (a.compressed initial).allowed (fun z => (m z).a - (m z).u) (fun i => (p i).k) :=
    Constraints.restore m p (a.model initial) _ hu ht
  rw [← card_pos, a.full_denominator, a.compress_incidence]
  exact ⟨initialCount_pos m p _ ha, exact_designation m p _ hu hv ha⟩

theorem zero_if_short (z : Z) (h : (m z).a < (m z).u ∨ (m z).b < (m z).v) :
    a.incidence initial = 0 := by
  rw [a.compress_incidence, impossible_marker m p _ z h]

#print axioms pack_mem
#print axioms full_denominator
#print axioms compress_incidence
#print axioms full_formula
#print axioms zero_if_short
end Dasef.Words.Atlas
