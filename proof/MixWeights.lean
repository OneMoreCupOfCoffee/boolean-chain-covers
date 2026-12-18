import Mix
import MixSync

/-! Explicit normalization after conditioning on the current schedule.
The room assumption B ≥ rK is independent of the partition of the cuts. -/

noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction Packing Projection
open scoped Classical

def uniformWeight (X : Type) [Fintype X] (_ : X) := (Fintype.card X : ℝ)⁻¹

theorem uniform_mean {X : Type} [Fintype X] (F : X → ℝ) :
    mean F = ∑ x, uniformWeight X x * F x := by
  unfold mean uniformWeight
  rw [← mul_sum, div_eq_inv_mul]

theorem uniform_total {X : Type} [Fintype X] (h : Nonempty X) :
    ∑ x, uniformWeight X x = 1 := by
  have hp : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold uniformWeight
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]

theorem uniform_nonneg {X : Type} [Fintype X] (x : X) :
    0 ≤ uniformWeight X x := by unfold uniformWeight; positivity

variable {r K : ℕ} {C G : Type} [Fintype C] [Fintype G] [DecidableEq G]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)

abbrev actual := move cls (synced cls hc t) (now cls hc t) t

theorem room (hB : r*K ≤ Fintype.card G) :
    Nonempty (FreeSlot (now cls hc t) ↪ Pinned.Free pinned) := by
  apply Function.Embedding.nonempty_of_card_le
  have hh := Fintype.card_le_of_surjective cls hc
  rw [Fintype.card_fin] at hh
  have h := (Nat.mul_le_mul_right K hh).trans hB
  change Fintype.card (Pinned.Free (pin (now cls hc t))) ≤ _
  rw [Pinned.free_card, Pinned.free_card, Fintype.card_prod,Fintype.card_fin]
  exact Nat.sub_le_sub_right h _

theorem choices (hB : r*K ≤ Fintype.card G) (p : Active cls hc t) :
    Nonempty (Assignment (Pinned.Free pinned) (Fin r) (actual cls hc t p)) := by
  obtain ⟨free⟩ := room cls hc t pinned hB
  exact ⟨(free, slots cls (synced cls hc t p) (now cls hc t) t)⟩

local instance activeFinite : Fintype (Active cls hc t) := by infer_instance

local instance moveFinite (p : Active cls hc t) (s : FreeSlot (now cls hc t)) :
    Fintype (actual cls hc t p s) := by infer_instance

theorem normalized (hB : r*K ≤ Fintype.card G) :
    ∑ d, weights (Pinned.Free pinned) (Fin r) (actual cls hc t)
      (uniformWeight (Active cls hc t)) d = 1 := by
  let h : ∀ p, Nonempty (Assignment (Pinned.Free pinned) (Fin r) (actual cls hc t p)) :=
    choices cls hc t pinned hB
  exact weights_total _ _ _ _ (uniform_total (exists_active cls hc t))

#print axioms uniform_mean
#print axioms uniform_total
#print axioms uniform_nonneg
#print axioms room
#print axioms choices
#print axioms normalized
end Dasef.Mix
