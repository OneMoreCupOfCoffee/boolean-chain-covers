import JointScheduleBase

/-! A target passing the schedule mask exposes the same block
injection as the original world and leaves all actual seeds intact. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization
open scoped Classical

variable {r K : ℕ} {C G S Ω A : Type} [Fintype C]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)
  (pinned : C ↪ G) (reg : Ω → Region r A G (Fin r)) (x : Ω → Words.Letter r)
  (fixed : Fin r → Equiv.Perm (Fin r)) (seeds : Fin r → S)
  (z : Shared.World cls hc K G S)
  (h : Decode.accepts cls hc t pinned (fun j => (fixed j,seeds j))
    (Shared.focus cls hc t G S z))

theorem focus_assignment :
    let d := Shared.focus cls hc t G S z
    ∀ i : Index r K,
      (Mix.plans cls hc t pinned reg x fixed
        (⟨d.2.1,h.1⟩,Pinned.restrict pinned ⟨d.2.2.1,h.2.1⟩,d.1.1)).block i =
        assignment cls hc z i := by
  intro d i
  have hp := (Shared.recover_fixed t z.1 (fixed := fixed) (seeds := seeds) h.2.2).1
  let σ := Mix.extend cls hc z.2.1
  rw [Mix.plans, Schedule.assigned]
  change (Pinned.extend pinned (Pinned.restrict pinned
      ⟨Shared.expose cls hc t G z.2.2,h.2.1⟩)
      (Schedule.slot cls σ (Mix.now cls hc t) i),
    Schedule.order cls σ hc (Packing.keep t fixed (Shared.exchange t z.1).1.1)
      (cls i.1,σ i.1 i.2) (Schedule.position cls i.1)) = _
  rw [hp, Shared.restored cls hc t z.2.2 pinned h.2.1 z.2.1 i]
  rfl

include h in
theorem focus_seed :
    History.lock t seeds (Shared.focus cls hc t G S z).1.2 = z.1.1.2 :=
  (Shared.recover_fixed t z.1 (fixed := fixed) (seeds := seeds) h.2.2).2

#print axioms focus_assignment
#print axioms focus_seed
end Dasef.Joint
