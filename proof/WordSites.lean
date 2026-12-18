import Designation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi

/-!
Physical sites are relabelled once, before the starting word is drawn.
The sample space still permits every letter at every site. Matching the
target skeleton fixes the frozen row and restricts every other site to
the two letters adjacent to its assigned cut.
-/

noncomputable section
namespace Dasef.Words
open Finset Designation

abbrev Letter (r : ℕ) := Fin (r+1)
abbrev Data (r : ℕ) (A : Type) := (Fin r → ℕ) × (Fin r → A)

variable {Z I Ω F A : Type} {r : ℕ} {m : Z → Marker} {p : I → Block}

abbrev Site (m : Z → Marker) (p : I → Block) (F : Type) :=
  (Σ z, Fin (m z).f) ⊕ (Σ i, Fin (p i).f) ⊕ F

structure Atlas (Ω F : Type) (r : ℕ) (A : Type) (m : Z → Marker) (p : I → Block) where
  label : Ω ≃ Site m p F
  tag : Z → Fin r × A
  cut : I → Fin r
  frozen : F → Letter r
  residue : F → Option (Fin r × A)

def left (j : Fin r) : Letter r := j.castSucc
def right (j : Fin r) : Letter r := j.succ

theorem distinct (j : Fin r) : left j ≠ right j := by
  unfold left right
  intro h
  have := congrArg Fin.val h
  simp at this

def chooseLetter {f : ℕ} (j : Fin r) (s : Finset (Fin f)) (x : Fin f) : Letter r :=
  if x ∈ s then left j else right j

def decode {f : ℕ} (j : Fin r) (u : Fin f → Letter r) :=
  univ.filter fun x => u x = left j

theorem decode_choose {f : ℕ} (j : Fin r) (s : Finset (Fin f)) :
    decode j (chooseLetter j s) = s := by
  ext x
  simp [decode, chooseLetter, (distinct j).symm]

theorem choose_decode {f : ℕ} (j : Fin r) (u : Fin f → Letter r) (x : Fin f)
    (h : u x = left j ∨ u x = right j) : chooseLetter j (decode j u) x = u x := by
  rcases h with h | h <;> simp [chooseLetter, decode, h, (distinct j).symm]

namespace Atlas
variable (a : Atlas Ω F r A m p)

abbrev State (m : Z → Marker) (p : I → Block) := MarkerState m × BlockState p

def localWord (s : State m p) : Site m p F → Letter r
  | .inl ⟨z,x⟩ => chooseLetter (a.tag z).1 (s.1 z) x
  | .inr (.inl ⟨i,x⟩) => chooseLetter (a.cut i) (s.2 i) x
  | .inr (.inr x) => a.frozen x

def pack (s : State m p) : Ω → Letter r := a.localWord s ∘ a.label

def read (u : Ω → Letter r) : State m p :=
  (fun z => decode (a.tag z).1 (fun x => u (a.label.symm (.inl ⟨z,x⟩))),
   fun i => decode (a.cut i) (fun x => u (a.label.symm (.inr (.inl ⟨i,x⟩)))))

def matchesWord (u : Ω → Letter r) : Prop :=
  (∀ z x, u (a.label.symm (.inl ⟨z,x⟩)) = left (a.tag z).1 ∨
          u (a.label.symm (.inl ⟨z,x⟩)) = right (a.tag z).1) ∧
  (∀ i x, u (a.label.symm (.inr (.inl ⟨i,x⟩))) = left (a.cut i) ∨
          u (a.label.symm (.inr (.inl ⟨i,x⟩))) = right (a.cut i)) ∧
  (∀ x, u (a.label.symm (.inr (.inr x))) = a.frozen x)

theorem read_pack (s : State m p) : a.read (a.pack s) = s := by
  apply Prod.ext
  · funext z
    simp only [read, pack, Function.comp_apply, Equiv.apply_symm_apply, localWord]
    exact decode_choose _ _
  · funext i
    simp only [read, pack, Function.comp_apply, Equiv.apply_symm_apply, localWord]
    exact decode_choose _ _

theorem pack_injective : Function.Injective a.pack :=
  Function.LeftInverse.injective (a.read_pack)

theorem pack_read {u : Ω → Letter r} (h : a.matchesWord u) : a.pack (a.read u) = u := by
  funext x
  obtain ⟨s,rfl⟩ := a.label.symm.surjective x
  rw [pack, Function.comp_apply, Equiv.apply_symm_apply]
  rcases s with ⟨z,y⟩ | ⟨i,y⟩ | y
  · exact choose_decode (a.tag z).1 (fun x => u (a.label.symm (.inl ⟨z,x⟩))) y (h.1 z y)
  · exact choose_decode (a.cut i) (fun x => u (a.label.symm (.inr (.inl ⟨i,x⟩)))) y (h.2.1 i y)
  · exact (h.2.2 y).symm

theorem pack_matches (s : State m p) : a.matchesWord (a.pack s) := by
  simp only [matchesWord, pack, Function.comp_apply, Equiv.apply_symm_apply, localWord, chooseLetter]
  exact ⟨fun _ _ => by split <;> simp,fun _ _ => by split <;> simp,fun _ => trivial⟩

theorem matches_iff (u : Ω → Letter r) : a.matchesWord u ↔ ∃ s, a.pack s = u :=
  ⟨fun h => ⟨a.read u,a.pack_read h⟩, by rintro ⟨s,rfl⟩; exact a.pack_matches s⟩

#print axioms Dasef.Words.distinct
#print axioms Dasef.Words.decode_choose
#print axioms Dasef.Words.choose_decode
#print axioms read_pack
#print axioms pack_injective
#print axioms pack_read
#print axioms pack_matches
#print axioms matches_iff
end Atlas
end Dasef.Words
