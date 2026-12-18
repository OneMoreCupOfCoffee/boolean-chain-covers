import Canon
import CornerGroup

/-! Identify the complete current free-site set of a skeleton.
This holds at every filling, including endpoints outside the central grid. -/
noncomputable section
namespace Dasef.Canon
open Finset Words Chains Corner
variable {n r : ℕ} {X J : Type}

theorem sizes {f f' : ℕ} {e : Fin f ↪ Fin n} {e' : Fin f' ↪ Fin n}
    (he : Set.range e = Set.range e') (x : Word n r) (j : Fin r) :
    f = f' ∧ (chosen e x j).card = (chosen e' x j).card := by
  have hu : univ.map e = univ.map e' := by
    ext y
    simpa [Set.mem_range] using Set.ext_iff.mp he y
  have hf : f = f' := by simpa using congrArg Finset.card hu
  subst f'
  exact ⟨rfl,chosen_card he x j⟩

variable {B : X → Fin r → Band} {S : J → Finset (Fin n)} (d : Frame B S)
  (a : X) (p : ∀ j, Finset (Fin (B a j).f))

def free (j : Fin r) : Fin (B a j).f ↪ Fin n where
  toFun k := (d.atSite a).symm (.inl ⟨j,k⟩)
  inj' := by
    intro k k' h
    have hs := Sum.inl.inj ((d.atSite a).symm.injective h)
    cases hs
    rfl

theorem free_choice (j : Fin r) : chosen (free d a j) (d.fill a p) j = p j :=
  d.read a p j

theorem free_range (j : Fin r) :
    Set.range (free d a j) = {z | z ∈ S (d.block a j) ∧
      (d.fill a p z = left j ∨ d.fill a p z = right j)} := by
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨(d.occupies a j j k).mpr rfl,?_⟩
    change d.fill a p ((d.atSite a).symm (.inl ⟨j,k⟩)) = left j ∨
      d.fill a p ((d.atSite a).symm (.inl ⟨j,k⟩)) = right j
    rw [d.on_free]
    unfold chooseLetter
    split <;> simp
  · rintro ⟨hp,hl⟩
    obtain ⟨⟨i,k⟩|u,rfl⟩ := (d.atSite a).symm.surjective z
    · have hi := (d.occupies a j i k).mp hp
      subst i
      exact ⟨k,rfl⟩
    · rw [d.on_fixed] at hl
      exact (hl.elim (d.avoids a j u hp).1 (d.avoids a j u hp).2).elim

#print axioms sizes
#print axioms free_choice
#print axioms free_range
end Dasef.Canon
