import Prefix

/-! Passing from simultaneous one-tile coverage to an explicit set of
permutations. Equal permutations assigned to different items cost once. -/
noncomputable section
namespace Dasef.Prefix
open Finset Corner
variable {n r : ℕ}

def covers (π : Equiv.Perm (Fin n)) (x : Word n r) : Prop :=
  ∀ (i : Fin r) (u : Fin n), (x u).val ≤ i.val ↔
    (π u).val < Fibre.initial (Layers.tally x) i

theorem one_word (x : Word n r) : ∃ π, covers π x := by
  have sorted (i j : Fin r) (h : i ≤ j) : cut x i ⊆ cut x j := by
    intro u hu
    exact (mem_cut x j u).mpr (((mem_cut x i u).mp hu).trans h)
  obtain ⟨π,hπ⟩ := common (fun _ : Unit => x)
    (fun _ _ i j => (le_total i j).imp (sorted i j) (sorted j i))
  exact ⟨π,hπ ()⟩

theorem pay {Y : Type} (items : Finset Y) (has : Y → Word n r → Prop)
    (h : ∀ y, ∃ π, ∀ x, has y x → covers π x) :
    ∃ P : Finset (Equiv.Perm (Fin n)), P.card ≤ items.card ∧
      ∀ y ∈ items, ∃ π ∈ P, ∀ x, has y x → covers π x := by
  classical
  choose π hp using h
  exact ⟨items.image π,card_image_le,fun y hy => ⟨π y,mem_image_of_mem π hy,hp y⟩⟩

theorem pay_words (E : Finset (Word n r)) :
    ∃ P : Finset (Equiv.Perm (Fin n)), P.card ≤ E.card ∧
      ∀ x ∈ E, ∃ π ∈ P, covers π x := by
  classical
  choose π hp using (one_word (n := n) (r := r))
  exact ⟨E.image π,card_image_le,fun x hx => ⟨π x,mem_image_of_mem π hx,hp x⟩⟩

#print axioms one_word
#print axioms pay
#print axioms pay_words
end Dasef.Prefix
