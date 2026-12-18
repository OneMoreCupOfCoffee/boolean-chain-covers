import CornerFrame
import MixSchedule

/-! The earlier statistic depends only on the word on nonexcluded blocks,
including when some moves have zero weight. -/
noncomputable section
namespace Dasef.Corner.Frame
open Finset Layout Packing Projection Words
open scoped Classical
attribute [local instance] Dasef.Mix.activeFinite Dasef.Mix.moveFinite
variable {r K n : ℕ} {C G A Ω : Type} [Fintype C] [Fintype G] [DecidableEq G] [Fintype Ω]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)

private theorem counts {X R : Type}
    (reg : Ω → Region r A X R) (u v : Ω → Letter r) (b : X × R)
    (h : ∀ x, reg x = .inr (.inl b) → u x = v x) :
    rowCount reg u b = rowCount reg v b := by
  funext c
  unfold rowCount
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr_right fun hx => by rw [h x hx]

theorem raw_agree (region : Ω → Region r A G (Fin r)) (u v : Ω → Letter r)
    (w : ℕ) (h : ∀ (g : Pinned.Free pinned) (i : Fin r) x,
        region x = .inr (.inl (g.val,i)) → u x = v x) :
    Mix.raw cls hc t pinned region u w = Mix.raw cls hc t pinned region v w := by
  have he (b : Pinned.Free pinned × Fin r) :
      cellCounts region u pinned (.inl b) = cellCounts region v pinned (.inl b) := by
    exact counts region u v (b.1.val,b.2) (h b.1 b.2)
  unfold Mix.raw
  apply sum_congr rfl
  intro d _
  congr 1
  rw [Ratios.product_moves, Ratios.product_moves]
  exact prod_congr rfl fun i _ => by rw [he]

variable {J X : Type} {B : X → Fin r → Chains.Band}
    {S : J → Finset (Fin n)} (d : Frame B S)

theorem frozen_raw (region : Fin n → Region r A G (Fin r)) (w : ℕ) (a : X)
    (hS : ∀ j (g : Pinned.Free pinned) i x, region x = .inr (.inl (g.val,i)) →
      x ∉ S (d.block a j))
    (c : Fin r → Bool) (z : Choices (B a) c) :
    Mix.raw cls hc t pinned region (d.render c ⟨a,z⟩) w =
      Mix.raw cls hc t pinned region (d.base a) w := by
  apply raw_agree
  intro g i x hx
  exact d.outside a (fun i => (z i).val) x (fun j => hS j g i x hx)

#print axioms raw_agree
#print axioms frozen_raw
end Dasef.Corner.Frame
