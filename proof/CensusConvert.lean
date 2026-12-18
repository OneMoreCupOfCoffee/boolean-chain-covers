import CensusBound

/-! The statistic is unchanged by the choice of equality test for classes. -/
noncomputable section
namespace Dasef.Census
open Finset Projection Words Layout.Schedule
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite
variable {r K : ℕ} (t : Fin r → Fin K) (w : ℕ)

def calibrated {C G : Type} [Fintype C] [Fintype G] [DecidableEq G]
    (cls : Fin r → C) (hc : Function.Surjective cls) (pinned : C ↪ G)
    [Fintype (FreeSlot (Mix.now cls hc t))] [DecidableEq (FreeSlot (Mix.now cls hc t))]
    (x : Block (Pinned.Free pinned) C (Fin r) → Letter r → ℕ) : ℝ :=
  ∑ d, weights (Pinned.Free pinned) (Fin r) (Mix.actual cls hc t)
    (Mix.uniformWeight (Mix.Active cls hc t)) d *
    ∏ b, Ratios.factor (x b)
      (Ratios.operation C (M := Mix.actual cls hc t)
        (Mix.op cls (Mix.synced cls hc t) (Mix.now cls hc t) t w) d b)

theorem calibrate {C G : Type} [Fintype C] [Fintype G] [DecidableEq G]
    (cls : Fin r → C) (hc : Function.Surjective cls) (pinned : C ↪ G)
    (a : Fintype (FreeSlot (Mix.now cls hc t)))
    (d : DecidableEq (FreeSlot (Mix.now cls hc t))) :
    evaluate t w cls hc pinned = @calibrated r K t w C G _ _ _ cls hc pinned a d := by
  revert a d
  let origA : Fintype (FreeSlot (Mix.now cls hc t)) := inferInstance
  let origD : DecidableEq (FreeSlot (Mix.now cls hc t)) := inferInstance
  intro a d
  rw [Subsingleton.elim d origD, Subsingleton.elim a origA]
  rfl

#print axioms calibrate
end Dasef.Census
