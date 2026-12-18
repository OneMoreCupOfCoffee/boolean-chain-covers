import DecodeLaw

/-! The sample space is the full product. Each component has uniform
mass, including a single uniform injection on all slots. -/
noncomputable section
namespace Dasef.Decode
open Finset Layout Realization PhysicalAverage Restriction
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite

theorem uniform_pair {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y) :
    Mix.uniformWeight (X × Y) p = Mix.uniformWeight X p.1 * Mix.uniformWeight Y p.2 := by
  rw [Mix.uniformWeight,Mix.uniformWeight,Mix.uniformWeight,Fintype.card_prod,Nat.cast_mul,
    mul_inv]

variable {r K : ℕ} {C G S : Type} [Fintype C] [Fintype G] [DecidableEq G]
  [Fintype S] (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)
  (pinned : C ↪ G)

omit [DecidableEq G] in
theorem draw_weight (z : Draw cls hc t G S) :
    Mix.uniformWeight (Draw cls hc t G S) z =
      (Average.weight (fun _ => Selection.uniform) z.1.1 *
       Average.weight (fun _ => Selection.uniform) z.1.2) *
      (Average.weight (fun _ => Selection.uniform) z.2.1 *
        (Mix.uniformWeight _ z.2.2.1 * Average.weight (fun _ => Selection.uniform) z.2.2.2)) := by
  rw [uniform_pair,uniform_pair,uniform_pair,uniform_pair]
  simp_rw [uniform_product]

include pinned in
theorem draw_total [Nonempty S] (hB : r*K ≤ Fintype.card G) :
    ∑ z, Mix.uniformWeight (Draw cls hc t G S) z = 1 :=
  Mix.uniform_total (draws_nonempty cls hc t pinned hB)

variable [DecidableEq S] [Nonempty S] (rest : Fin r → Equiv.Perm (Fin r) × S)

theorem acceptance (hB : r*K ≤ Fintype.card G) :
    mean (fun z : Draw cls hc t G S => if accepts cls hc t pinned rest z then 1 else 0) =
      Mix.price C G (Equiv.Perm (Fin r) × S) r K := by
  have he := masked_sum cls hc t pinned rest (fun _ _ => 1)
  have hf : masked cls hc t pinned rest (fun _ _ => 1) =
      fun z => if accepts cls hc t pinned rest z then 1 else 0 := by
    funext z
    rw [masked_eq]
    split <;> rfl
  rw [hf] at he
  simpa only [mul_one, uniform_total, Mix.schedule_total cls hc t pinned hB] using he

#print axioms uniform_pair
#print axioms draw_weight
#print axioms draw_total
#print axioms acceptance
end Dasef.Decode
