import OuterCubeBase
import HullRead

/-! The product of near-pivot choices uses the full free cube.
Labeling makes the resulting words distinct even across skeletons. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Chains
open scoped Classical

variable {X J : Type} [Fintype X] {n r : ℕ} {S : J → Finset (Fin n)}
    (B : X → Fin r → Band) (d : Frame B S)

theorem frame_count (Lb : d.Labeling) (L : ℕ) (E : Finset (Word n r))
    (hnear : ∀ a z, (∀ i, z i ∈ near (B a i) L) → d.fill a z ∈ E) :
    (∑ a, ∏ i, (near (B a i) L).card) ≤ E.card := by
  let Y := Σ a, ∀ i, ↥(near (B a i) L)
  let place (y : Y) : ↥E :=
    ⟨d.fill y.1 (fun i => (y.2 i).val),hnear _ _ (fun i => (y.2 i).property)⟩
  have hi : Function.Injective place := by
    rintro ⟨a,z⟩ ⟨b,w⟩ he
    have hh : (⟨a,fun i => (z i).val⟩ : Σ c, ∀ i, Finset (Fin (B c i).f)) =
        ⟨b,fun i => (w i).val⟩ :=
      Hull.fill_injective d Lb (congrArg Subtype.val he)
    have hab : a = b := congrArg Sigma.fst hh
    subst b
    have hw : (fun i => (z i).val) = (fun i => (w i).val) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    have hzw : z = w := funext fun i => Subtype.ext (congrFun hw i)
    subst w
    rfl
  simpa only [Y,Fintype.card_sigma,Fintype.card_pi,Fintype.card_coe] using
    Fintype.card_le_of_injective place hi

#print axioms frame_count
end Dasef.Outer
