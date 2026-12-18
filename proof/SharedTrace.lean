import SharedWorld
import SharedSwapRead

/-! Exposing a cell does not resample the groups or marker components.
All accepted cells see one history at every cut and band. -/
noncomputable section
namespace Dasef.Shared
open Layout Schedule Restriction Realization
open scoped Classical
variable {C G S : Type} {r K : ℕ} [Fintype C]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)

variable {A : Type} (codec : History.Component r G S ≃ A)

def markers (z : World cls hc K G S) (j : Fin r) (k : Fin K) :=
  codec (z.2.2 (cls j,Mix.extend cls hc z.2.1 j k),z.1.1.1 (j,k),z.1.1.2 (j,k))

theorem matches_history (pinned : C ↪ G) (fixed : Fin r → Equiv.Perm (Fin r))
    (seeds : Fin r → S) (z : World cls hc K G S)
    (h : Decode.accepts cls hc t pinned (fun j => (fixed j,seeds j)) (focus cls hc t G S z)) :
    let d := focus cls hc t G S z
    Mix.history cls hc t pinned fixed seeds codec
      (⟨d.2.1,h.1⟩,Pinned.restrict pinned ⟨d.2.2.1,h.2.1⟩,d.1.1) d.1.2 =
        markers cls hc codec z := by
  obtain ⟨hp,hs⟩ := recover_fixed t z.1 (fixed:=fixed) (seeds:=seeds) h.2.2
  funext j k
  change codec (Pinned.extend pinned (Pinned.restrict pinned
      ⟨expose cls hc t G z.2.2,h.2.1⟩)
      (slot cls (Mix.extend cls hc z.2.1) (Mix.now cls hc t) (j,k)),
    Packing.keep t fixed (exchange t z.1).1.1 (j,k),
    History.lock t seeds (exchange t z.1).1.2 (j,k)) = _
  rw [hp,hs]
  exact congrArg (fun g => codec (g,z.1.1.1 (j,k),z.1.1.2 (j,k)))
    (restored cls hc t z.2.2 pinned h.2.1 z.2.1 (j,k))

#print axioms matches_history
end Dasef.Shared
