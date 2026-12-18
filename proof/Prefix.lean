import PrefixCuts
import CanonTile
import ChainPrefix

/-! One permutation covers all words of a tile, simultaneously at all cuts.
Here the output permutation sends a physical site to its zero-based position. -/
noncomputable section
namespace Dasef.Prefix
open Finset Corner Chains
open scoped Classical
variable {n r : ℕ}

/-- A family of words may have any index type. Its distinct physical cuts
still form a finite family because the ambient set of sites is finite. -/
theorem common {Y : Type} (x : Y → Word n r)
    (h : ∀ a b i j, cut (x a) i ⊆ cut (x b) j ∨ cut (x b) j ⊆ cut (x a) i) :
    ∃ π : Equiv.Perm (Fin n), ∀ (a : Y) (i : Fin r) (u : Fin n),
      ((x a u).val ≤ i.val ↔ (π u).val < Fibre.initial (Layers.tally (x a)) i) := by
  let F := univ.filter fun s : Finset (Fin n) => ∃ a i, cut (x a) i = s
  have nested : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S := by
    intro S hS T hT
    obtain ⟨a,i,rfl⟩ := (mem_filter.mp hS).2
    obtain ⟨b,j,rfl⟩ := (mem_filter.mp hT).2
    exact h a b i j
  obtain ⟨π,hπ⟩ := Chains.common_order F nested
  refine ⟨π.symm,?_⟩
  intro a i u
  have he := hπ (cut (x a) i) (mem_filter.mpr ⟨mem_univ _,a,i,rfl⟩)
  rw [cut_size] at he
  rw [← mem_cut,← he]
  simp only [Chains.initial,mem_map_equiv,mem_filter,mem_univ,true_and]

variable {X A : Type} {K N : ℕ} {B : X → Fin r → Band} {reg : LayoutMap n r K A}
    (d : Frame B (pool reg)) (a : X) (fixed : Fin r → Fin N)
    (ω : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r N)

theorem tile (y : ∀ j, Fin (B a j).count) :
    ∃ π : Equiv.Perm (Fin n), ∀ p : ∀ j, Finset (Fin (B a j).f),
      (∀ i, (B a i).k ≤ (p i).card ∧ (p i).card ≤ (B a i).k + (B a i).w) →
      Canon.frameLabel d a p fixed ω = y →
      ∀ (i : Fin r) (u : Fin n),
        ((d.fill a p u).val ≤ i.val ↔
          (π u).val < Fibre.initial (Layers.tally (d.fill a p)) i) := by
  let Y := {p : ∀ j, Finset (Fin (B a j).f) //
      (∀ i, (B a i).k ≤ (p i).card ∧ (p i).card ≤ (B a i).k + (B a i).w) ∧
        Canon.frameLabel d a p fixed ω = y}
  have hn (p q : Y) := Canon.frame_nested d a fixed ω p.property.1 q.property.1
    (p.property.2.trans q.property.2.symm)
  obtain ⟨π,hπ⟩ := common (fun p : Y => d.fill a p.val)
    (fun p q => comparable d a p.val q.val (hn p q))
  exact ⟨π,fun p hp he => hπ ⟨p,hp,he⟩⟩

#print axioms common
#print axioms tile
end Dasef.Prefix
