import WordSites
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The rank and hash vectors computed from all letters of the original word.
The frozen term includes contributions from all larger labels at active sites. -/
noncomputable section
namespace Dasef.Words
open Finset Designation

variable {Z I Ω F A : Type} {r : ℕ} {m : Z → Marker} {p : I → Block}

def ranks (c : Letter r) : Fin r → ℕ := fun j => if c.val ≤ j.val then 1 else 0

theorem ranks_step (j : Fin r) : ranks (left j) = ranks (right j) + Pi.single j 1 := by
  funext k
  by_cases h : k = j
  · subst k
    simp [ranks, left, right]
  · have hl : k.val ≠ j.val := fun he => h (Fin.ext he)
    have he : j.val ≤ k.val ↔ j.val + 1 ≤ k.val := by omega
    simp [ranks, left, right, Pi.single_eq_of_ne h, he]

variable [AddCommGroup A]

def contribution (tag : Option (Fin r × A)) (c : Letter r) : Data r A :=
  (ranks c, match tag with
  | none => 0
  | some (j,z) => if c.val ≤ j.val then Pi.single j z else 0)

def markerWeight (z : Fin r × A) : Data r A := (Pi.single z.1 1, Pi.single z.1 z.2)
def blockWeight (j : Fin r) : Data r A := (Pi.single j 1, 0)

theorem marker_step (z : Fin r × A) :
    contribution (some z) (left z.1) = contribution (some z) (right z.1) + markerWeight z := by
  apply Prod.ext
  · exact ranks_step _
  · simp [contribution, left, right, markerWeight]

theorem block_step (j : Fin r) :
    contribution (A := A) none (left j) = contribution none (right j) + blockWeight j := by
  exact Prod.ext (ranks_step _) (zero_add _).symm

theorem row_total {f : ℕ} (t : Option (Fin r × A)) (j : Fin r) (v : Data r A)
    (h : contribution t (left j) = contribution t (right j) + v)
    (s : Finset (Fin f)) :
    (∑ x, contribution t (chooseLetter j s x)) =
       (∑ _ : Fin f, contribution t (right j)) + s.card • v := by
  calc
    _ = ∑ x : Fin f, (contribution t (right j) + if x ∈ s then v else 0) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ s <;> simp [chooseLetter, hx, h]
    _ = _ := by rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const]

namespace Atlas
variable (a : Atlas Ω F r A m p)

def location : Site m p F → Option (Fin r × A)
  | .inl ⟨z,_⟩ => some (a.tag z)
  | .inr (.inl _) => none
  | .inr (.inr y) => a.residue y

def observe [Fintype Ω] (u : Ω → Letter r) : Data r A :=
  ∑ x, contribution (a.location (a.label x)) (u x)

theorem rank_card [Fintype Ω] (u : Ω → Letter r) (j : Fin r) :
    (a.observe u).1 j = (univ.filter fun x => (u x).val ≤ j.val).card := by
  simp only [observe, Prod.fst_sum, sum_apply, contribution, ranks, ← sum_filter, sum_const,
    smul_eq_mul, mul_one]

theorem hash_sum [Fintype Ω] (u : Ω → Letter r) (j : Fin r) :
    (a.observe u).2 j =
    ∑ x, match a.location (a.label x) with
         | none => 0
         | some (k,z) => if k = j ∧ (u x).val ≤ j.val then z else 0 := by
  rw [observe, Prod.snd_sum, sum_apply]
  refine sum_congr rfl fun x _ => ?_
  cases a.location (a.label x) with
  | none => rfl
  | some t =>
    rcases t with ⟨k,z⟩
    by_cases he : k = j
    · subst k
      by_cases h : (u x).val ≤ j.val <;> simp [contribution, h]
    · by_cases h : (u x).val ≤ k.val <;> simp [contribution, he, h]

variable [Fintype Z] [Fintype I] [Fintype F]
def baseline : Data r A :=
  (∑ z, ∑ _ : Fin (m z).f, contribution (some (a.tag z)) (right (a.tag z).1)) +
  (∑ i, ∑ _ : Fin (p i).f, contribution none (right (a.cut i))) +
  ∑ y, contribution (a.residue y) (a.frozen y)

def model (initial : Data r A) : Constraints Z I (Data r A) :=
  ⟨a.baseline,initial,fun z => markerWeight (a.tag z),fun i => blockWeight (a.cut i)⟩

theorem observe_pack [Fintype Ω] (initial : Data r A) (s : State m p) :
    a.observe (a.pack s) =
      (a.model initial).total (fun z => (s.1 z).card) (fun i => (s.2 i).card) := by
  classical
  let f := fun x => contribution (a.location x) (a.localWord s x)
  change (∑ x, f (a.label x)) = _
  rw [Equiv.sum_comp a.label f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_sigma]
  have hm (z : Z) := row_total _ _ _ (marker_step (a.tag z)) (s.1 z)
  have hi (i : I) := row_total _ _ _ (block_step (A := A) (a.cut i)) (s.2 i)
  simp only [f, location, localWord, hm, hi, sum_add_distrib, model, Constraints.total, baseline]
  exact (show ∀ u v w x y : Data r A, (u+v)+((w+x)+y) = u+w+y+v+x from
    fun _ _ _ _ _ => by ac_rfl) _ _ _ _ _

#print axioms Dasef.Words.ranks_step
#print axioms Dasef.Words.marker_step
#print axioms Dasef.Words.block_step
#print axioms Dasef.Words.row_total
#print axioms rank_card
#print axioms hash_sum
#print axioms observe_pack
end Atlas
end Dasef.Words
