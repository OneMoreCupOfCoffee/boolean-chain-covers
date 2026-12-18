import MixPlans
import LayoutHistory

/-! Construct the history for each schedule and seed tuple. Observation
of the target at its current offsets is a single physical condition. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Packing Realization Words
open scoped Classical

variable {r K : ℕ} {C G A Ω S : Type} [Fintype C]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)
  (fixed : Fin r → Equiv.Perm (Fin r)) (seeds : Fin r → S)
  (codec : History.Component r G S ≃ A)

def history (a : State cls hc t pinned) (s : Index r K → S) :=
  History.H cls (synced cls hc t a.1) (now cls hc t) pinned a.2.1
    (keep t fixed a.2.2) (History.lock t seeds s) codec

theorem marker (a : State cls hc t pinned) (s : Index r K → S) (j : Fin r) :
    history cls hc t pinned fixed seeds codec a s j (t j) =
      codec (pinned (cls j), fixed j, seeds j) := by
  have h := (slot_iff cls (synced cls hc t a.1) (now cls hc t) (j,t j) (cls j)).mpr
    ⟨rfl,aligned cls hc t a.1 j⟩
  unfold history History.H History.groupAt
  rw [h,Pinned.extend_left]
  simp only [keep,History.lock,ite_true]

variable [Fintype Ω] [AddCommGroup A] (region : Ω → Region r A G (Fin r))
  (observed : Ω → Letter r)

theorem observe (base l : Fin r → ℕ) (w : ℕ) (b : State cls hc t pinned)
    (h : (∑ x, contribution ((plans cls hc t pinned region observed fixed b).residue x)
        (observed x)) =
      ((fun j => base j + (t j).val * (w + 1)), fun j => codec (pinned (cls j), fixed j, seeds j)) +
        (l,0)) (a : State cls hc t pinned) (s : Index r K → S) :
    (∑ x, contribution ((plans cls hc t pinned region observed fixed a).residue x) (observed x)) =
      BandShift.target base (history cls hc t pinned fixed seeds codec a s) t w + (l,0) := by
  simp only [BandShift.target,marker]
  exact h

#print axioms marker
#print axioms observe
end Dasef.Mix
