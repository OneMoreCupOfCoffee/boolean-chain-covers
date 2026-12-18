import Regional
import MarkerTuple
import WordSites
import Mathlib.Data.Fintype.Option

/-! One row for each marker region plus one unused row. The unused row
takes an empty cut and a constant test even when that row has size zero. -/
noncomputable section
namespace Dasef.Fibre
open Finset Layers Conditional Designation Designation.Block Words
variable {r : ℕ} {A : Type} [AddCommGroup A] [DecidableEq A]
  (s : Option (Fin r) → ℕ) (ρ : ∀ j, Fin (s (some j)) → A)

abbrev Word := Sites s → Letter r
abbrev Counts (r : ℕ) := Option (Fin r) → Letter r → ℕ

def cut : Option (Fin r) → Finset (Letter r)
  | none => ∅
  | some j => univ.filter fun c => c.val ≤ j.val

def count (T : Counts r) (j : Fin r) := ∑ c ∈ cut (some j), T (some j) c

def marker (w : Word s) (j : Fin r) :=
  ∑ x ∈ sites (cut (some j)) (fun i => w ⟨some j,i⟩), ρ j x

def test (z : Fin r → A) : ∀ b, Finset (Fin (s b)) → ℝ
  | none => fun _ => 1
  | some j => MarkerHash.atom (ρ j) (z j)

def atom (T : Counts r) (j : Fin r) := MarkerHash.probability (ρ j) (count T j)

theorem observed (z : Fin r → A) (w : Word s) :
    (∏ b, test s ρ z b (sites (cut b) (fun i => w ⟨b,i⟩))) =
      if marker s ρ w = z then 1 else 0 := by
  rw [Fintype.prod_option, show test s ρ z none = fun _ => 1 from rfl, one_mul]
  simp only [test, MarkerHash.atom, Fintype.prod_ite_zero, prod_const_one,
    funext_iff, marker]

theorem tested (z : Fin r → A) (T : Counts r) :
    (∏ b, draw (rank (s b) (∑ c ∈ cut b, T b c)) (test s ρ z b)) =
      ∏ j, atom s ρ T j (z j) := by
  have he : (rank (s none) (∑ c ∈ cut none, T none c)).Nonempty :=
    ⟨∅,mem_rank.mpr (by simp [cut])⟩
  rw [Fintype.prod_option, show test s ρ z none = fun _ => 1 from rfl,
    draw_const he, one_mul]
  rfl

def hits (T : Counts r) (z : Fin r → A) :=
  (univ.filter fun w => table s w = T).filter fun w => marker s ρ w = z

theorem hit_count (T : Counts r) (z : Fin r → A) :
    ((hits s ρ T z).card : ℝ) =
      (univ.filter fun w : Word s => table s w = T).card *
       ∏ j, atom s ρ T j (z j) := by
  let F (w : Word s) := if marker s ρ w = z then (1 : ℝ) else 0
  have h := joint s T cut (test s ρ z)
  rw [tested, Fintype.card_subtype] at h
  simp only [observed] at h
  refine Eq.trans ?_ h
  change _ = ∑ w : {w // table s w = T}, F w.1
  rw [← sum_subtype (univ.filter fun w => table s w = T) (by simp) F]
  simp [F, hits]

theorem table_event (m : Letter r → ℕ) (z : Fin r → A) :
    ((MarkerTuple.slice (words (Sites s) m) (marker s ρ) z).card : ℝ) =
    ∑ T ∈ tables s m, ((hits s ρ T z).card : ℝ) := by
  let L := MarkerTuple.slice (words (Sites s) m) (marker s ρ) z
  have maps : ∀ w ∈ L, table s w ∈ tables s m :=
    fun w hw => mem_image_of_mem _ (mem_filter.mp hw).1
  rw [← Nat.cast_sum, card_eq_sum_card_fiberwise maps]
  apply congrArg Nat.cast
  refine sum_congr rfl fun T hT => ?_
  have hf := (mem_tables _ _ _).mp hT
  apply congrArg Finset.card
  ext w
  simp only [L, MarkerTuple.slice, hits, mem_words, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · rintro ⟨ht,hz⟩
    refine ⟨⟨?_,hz⟩,ht⟩
    funext c
    rw [← column s, ht, hf.2]

#print axioms observed
#print axioms tested
#print axioms hit_count
#print axioms table_event
end Dasef.Fibre
