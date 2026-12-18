import OuterFrameOrder
import OuterFrameCount

/-! Multiply the independent row counts and sum over the skeletons.
The comparison region need only contain the near-pivot fillings. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Chains
open scoped Classical
variable {X A : Type} [Fintype X] {n r K : ℕ} {reg : LayoutMap n r K A}

theorem frame_product (b : Fin r → Band) (L : ℕ)
    (h : ∀ i, L * (b i).count ≤ 2 * (near (b i) L).card) :
    L ^ r * (∏ i, (b i).count) ≤ 2 ^ r * ∏ i, (near (b i) L).card := by
  have he : (∏ i, L * (b i).count) ≤ ∏ i, 2 * (near (b i) L).card :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => h i)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using he

theorem frame_bound (Good : Word n r → Prop) (B : X → Fin r → Band)
    (d : Frame B (pool reg)) (Lb : d.Labeling)
    (hcover : ∀ x, Good x → ∃ a z, d.fill a z = x ∧
      ∀ i, (B a i).k ≤ (z i).card ∧ (z i).card ≤ (B a i).k + (B a i).w)
    (L : ℕ) (h : ∀ a i, L * (B a i).count ≤ 2 * (near (B a i) L).card)
    (E : Finset (Word n r))
    (hnear : ∀ a z, (∀ i, z i ∈ near (B a i) L) → d.fill a z ∈ E) :
    ∃ P : Central.Perms n, L^r * P.card ≤ 2^r * E.card ∧ ∀ x, Good x → Central.hits P x := by
  obtain ⟨P,hp,hc⟩ := frame_cover Good B d hcover
  refine ⟨P,?_,hc⟩
  refine le_trans (Nat.mul_le_mul_left _ hp) ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (frame_count B d Lb L E hnear))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun a _ => frame_product (B a) L (h a)

#print axioms frame_product
#print axioms frame_bound
end Dasef.Outer
