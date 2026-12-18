import CanonMatch

/-! Each current label tuple has a pivot witness. At each cut its entire
in-band fibre lies on one chain. Comparability is per cut. -/
noncomputable section
namespace Dasef.Canon
open Finset Corner Chains
variable {X A : Type} {n r K N : ℕ}
    {B : X → Fin r → Band} {reg : LayoutMap n r K A}
    (d : Frame B (pool reg)) (a : X)
    (fixed : Fin r → Fin N) (ω : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r N)

theorem frame_surjective (y : ∀ j, Fin (B a j).count) :
    ∃ p : ∀ j, Finset (Fin (B a j).f),
      (∀ i, (p i).card = (B a i).pivot) ∧ frameLabel d a p fixed ω = y := by
  let σ (j : Fin r) := orientation (free d a j) (ω (fixed j) (d.block a j))
  let u (j : Fin r) := ((B a j).relabel (σ j)).symm (y j)
  refine ⟨fun j => (B a j).anchor (u j),fun j => (B a j).anchor_rank (u j),?_⟩
  funext j
  change (B a j).relabel (σ j)
    ((B a j).owner ((B a j).physical (σ j)) ((B a j).anchor (u j))) = y j
  rw [Band.owner_anchor]
  exact Equiv.apply_symm_apply _ _

variable {p q : ∀ j, Finset (Fin (B a j).f)}

theorem frame_nested
    (hp : ∀ i, (B a i).k ≤ (p i).card ∧ (p i).card ≤ (B a i).k + (B a i).w)
    (hq : ∀ i, (B a i).k ≤ (q i).card ∧ (q i).card ≤ (B a i).k + (B a i).w)
    (he : frameLabel d a p fixed ω = frameLabel d a q fixed ω)
    (j : Fin r) : p j ⊆ q j ∨ q j ⊆ p j := by
  let b := B a j
  let σ := orientation (free d a j) (ω (fixed j) (d.block a j))
  let D := b.physical σ
  have ho : b.owner D (p j) = b.owner D (q j) := (b.relabel σ).injective (congrFun he j)
  have hu := (b.owner_iff D (p j) (q j) (hp j) (hq j)).mp ho
  rcases le_total (p j).card (q j).card with h|h
  · exact Or.inl (D.nested _ (subset_univ _) _ (subset_univ _) hu h)
  · exact Or.inr (D.nested _ (subset_univ _) _ (subset_univ _) hu.symm h)

theorem frame_unique
    (hp : ∀ i, (B a i).k ≤ (p i).card ∧ (p i).card ≤ (B a i).k + (B a i).w)
    (hq : ∀ i, (B a i).k ≤ (q i).card ∧ (q i).card ≤ (B a i).k + (B a i).w)
    (he : frameLabel d a p fixed ω = frameLabel d a q fixed ω)
    (hc : ∀ i, (p i).card = (q i).card) : p = q := by
  funext j
  rcases frame_nested d a fixed ω hp hq he j with h|h
  · exact eq_of_subset_of_card_le h (hc j).ge
  · exact (eq_of_subset_of_card_le h (hc j).le).symm

#print axioms frame_surjective
#print axioms frame_nested
#print axioms frame_unique
end Dasef.Canon
