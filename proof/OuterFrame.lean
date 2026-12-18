import OuterFramePrice
import OuterCube

/-! The sum of all frame label counts is controlled by words near
the pivots in the full free cubes, even for clipped bands. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Chains
open scoped Classical
variable {X A : Type} [Fintype X] {n r K : ℕ} {reg : LayoutMap n r K A}

theorem frame (Good : Word n r → Prop) (B : X → Fin r → Band)
    (d : Frame B (pool reg)) (Lb : d.Labeling)
    (hcover : ∀ x, Good x → ∃ a z, d.fill a z = x ∧
      ∀ i, (B a i).k ≤ (z i).card ∧ (z i).card ≤ (B a i).k + (B a i).w)
    (L : ℕ) (hL : 1 ≤ L) (hf : ∀ a i, 100 * L^2 ≤ (B a i).f)
    (E : Finset (Word n r))
    (hnear : ∀ a z, (∀ i, z i ∈ near (B a i) L) → d.fill a z ∈ E) :
    ∃ P : Central.Perms n, L^r * P.card ≤ 2^r * E.card ∧ ∀ x, Good x → Central.hits P x :=
  frame_bound Good B d Lb hcover L (fun a i => cube (B a i) L hL (hf a i)) E hnear

#print axioms frame
end Dasef.Outer
