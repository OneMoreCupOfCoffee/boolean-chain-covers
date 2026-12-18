import JointKernel
import PhysicalLaw
import LayoutHistory

/-! A target viewed under one predetermined table of seeds. No band
of the schedule is redrawn or locked inside this expression. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

def facing (i : Index r K) : SCD (band d t w l h i).cube :=
  (band d t w l h i).physical (Orient.orders d i ω (s i))

abbrev required := blocks d t w l h (facing d t w l h ω s)

variable [AddCommGroup A] [DecidableEq A] [Fintype A]
    (H : Fin r → Fin K → A) (L : Finset (Ω → Letter r))

abbrev chart := atlas d t w l h (facing d t w l h ω s) H

def probe :=
  Dasef.Path.sample (chart d t w l h ω s H) H t d.target L

theorem probe_replace (e : Plan Ω (Index r K) G R A r) (H' : Fin r → Fin K → A)
    (L' : Finset (Ω → Letter r)) (s' : Index r K → Fin N)
    (hd : d = e) (hh : H = H') (hl : L = L') (hs : s = s') :
    ∃ h' : valid e t w l, probe d t w l h ω s H L = probe e t w l h' ω s' H' L' := by
  subst e H' L' s'
  exact ⟨h,rfl⟩

theorem probe_lock (fixed : Fin r → Fin N) :
    Dasef.Path.sample (atlas d t w l h
      (fun i => Orient.oriented d t w l h (Orient.orders d) fixed ω i (s i)) H)
      H t d.target L = probe d t w l h ω (History.lock t fixed s) H L := by
  have he : (fun i => Orient.oriented d t w l h (Orient.orders d) fixed ω i (s i)) =
      facing d t w l h ω (History.lock t fixed s) := by
    funext i
    unfold Orient.oriented facing History.lock
    by_cases hi : i.2 = t i.1 <;> simp only [hi,↓reduceIte]
  exact congrArg (fun D => Dasef.Path.sample (atlas d t w l h D H) H t d.target L) he

#print axioms probe_replace
#print axioms probe_lock
end Dasef.Joint
