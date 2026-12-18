import CentralRound

/-! One permutation suffices for every in-band filling of a fixed
label tuple on a frame. No averaging over the orientations is needed. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Chains
open scoped Classical

variable {X A : Type} [Fintype X] {n r K : ℕ} {reg : LayoutMap n r K A}
    (Good : Word n r → Prop) (B : X → Fin r → Band) (d : Frame B (pool reg))

theorem frame_cover
    (hcover : ∀ x, Good x → ∃ a z, d.fill a z = x ∧
      ∀ i, (B a i).k ≤ (z i).card ∧ (z i).card ≤ (B a i).k + (B a i).w) :
    ∃ P : Central.Perms n, P.card ≤ (∑ a, ∏ i, (B a i).count) ∧
      ∀ x, Good x → Central.hits P x := by
  let Y := Σ a, ∀ i, Fin (B a i).count
  let seed : Fin r → Fin 1 := fun _ => 0
  let table : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r 1 := fun _ _ => Equiv.refl _
  choose π hπ using (fun y : Y => Prefix.tile d y.1 seed table y.2)
  refine ⟨univ.image π,card_image_le.trans ?_,?_⟩
  · rw [card_univ]
    simp only [Y,Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin,le_refl]
  · intro x hx
    obtain ⟨a,z,rfl,hz⟩ := hcover x hx
    let y : Y := ⟨a,Canon.frameLabel d a z seed table⟩
    exact ⟨π y,mem_image_of_mem π (mem_univ y),hπ y z hz rfl⟩

#print axioms frame_cover
end Dasef.Outer
