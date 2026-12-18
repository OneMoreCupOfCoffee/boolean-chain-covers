import CornerEarlier
import CornerPhysical
import CornerSizes
import CornerGrid

/-! A group tuple already determines its partition by equality.
No extra counting factor is needed for class labels. -/
noncomputable section
namespace Dasef.Corner
open Finset Words Layout Conditional
open scoped Classical

variable {r n K : ℕ} {A X : Type}
abbrev Group (K : ℕ) := Fin ⌈root K^20⌉₊
abbrev Query (r K : ℕ) := (Group K × Fin r) × Fin r
abbrev LayoutMap (n r K : ℕ) (A : Type) := Fin n → Region r A (Group K) (Fin r)

def pool (reg : LayoutMap n r K A) (j : Query r K) : Finset (Fin n) :=
  univ.filter fun x => reg x = .inr (.inl j.1)

def classes (g : Fin r → Group K) (i : Fin r) : Set.range g := ⟨g i,i,rfl⟩

theorem onto (g : Fin r → Group K) : Function.Surjective (classes g) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

def ids (g : Fin r → Group K) : Set.range g ↪ Group K :=
  ⟨Subtype.val,Subtype.val_injective⟩

def likelihood (reg : LayoutMap n r K A) (t : Fin r → Fin K) (w : ℕ)
    (g : Fin r → Group K) (u : Word n r) :=
  Mix.raw (classes g) (onto g) t (ids g) reg u w

namespace Frame
variable {B : X → Fin r → Chains.Band} {reg : LayoutMap n r K A}
    (d : Frame B (pool reg))

def groups (a : X) (i : Fin r) : Group K := (d.block a i).1.1

theorem fixed_likelihood (t : Fin r → Fin K) (w : ℕ) (a : X) (c : Face r)
    (z : Choices (B a) c) :
    likelihood reg t w (d.groups a) (d.render c ⟨a,z⟩) =
      likelihood reg t w (d.groups a) (d.base a) := by
  unfold likelihood
  apply frozen_raw
  intro j g i x hx hz
  have he := (mem_filter.mp hz).2
  have he' : g.val = (d.block a j).1.1 :=
    congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (hx.symm.trans he)))
  exact g.property ⟨classes (d.groups a) j,he'.symm⟩

theorem earlier (t : Fin r → Fin K) (w : ℕ) (a : X) {threshold : ℝ}
    (h : likelihood reg t w (d.groups a) (d.base a) < threshold)
    (c : Face r) (z : Choices (B a) c) :
    ∃ g, likelihood reg t w g (d.render c ⟨a,z⟩) < threshold :=
  ⟨d.groups a,by rw [fixed_likelihood]; exact h⟩
end Frame

theorem layer_size (m : Letter r → ℕ) (hm : ∑ x, m x = n) :
    Fintype.card (Row n m) = Nat.multinomial univ m := by
  unfold Row
  rw [Fintype.card_subtype]
  exact Layers.words_card m (by simpa using hm : ∑ i, m i = Fintype.card (Fin n))

#print axioms onto
#print axioms Frame.fixed_likelihood
#print axioms Frame.earlier
#print axioms layer_size
end Dasef.Corner
