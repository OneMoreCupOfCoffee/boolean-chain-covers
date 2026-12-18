import JointCheck
import JointFactor

/-! The exact local sample is a marginal of the common ordered law.
All zero terms, including failed starts, remain zero. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

variable [Fintype A] [DecidableEq A] [AddCommGroup A] (H : Fin r → Fin K → A)

def integrand (y : Ω → Letter r) :=
  if (chart d t w l h ω s H).matchesWord y then
    follow (marks d t H) (past H t) (future H t) (markView d y) *
      tileDraw (required d t w l h ω s) t (selected d) (mainView d y)
  else 0

theorem evaluate (y : Ω → Letter r) :
    integrand d t w l h ω s H y = cost (retarget d y) t w l ω s H d.target := by
  unfold integrand
  split
  · rename_i hm
    have e : Compatible d y := compatible (d:=d) (t:=t) (w:=w) (l:=l) (h:=h)
      (D:=facing d t w l h ω s) (H:=H) hm
    by_cases hc : counts d t w l h y
    · rw [cost_product _ _ _ _ _ _ _ _ e.reverse (can_start d t w l h y e hc)
        ((ranks_iff d t w l h y e).mp hc)]
      exact congrArg₂ (· * ·) (reprice_markers d t y H e) (reprice_blocks d t w l h ω s y e hc)
    · rw [cost_zero _ _ _ _ _ _ _ _ (fun he => hc ((ranks_iff d t w l h y e).mpr he.2))]
      have he : tileDraw (required d t w l h ω s) t (selected d) (mainView d y) = 0 := by
        apply ite_eq_right
        exact hc
      rw [he,mul_zero]
  · rename_i hn
    refine (cost_zero _ _ _ _ _ _ _ _ ?_).symm
    intro he
    have hy : Compatible d y := he.1.reverse
    exact hn (hy.matches (m:=marks d t H) (p:=required d t w l h ω s)
      (fun _ => rfl) (fun _ => rfl))

theorem marginal (L : Finset (Ω → Letter r)) :
    probe d t w l h ω s H L =
      draw L (fun y => cost (retarget d y) t w l ω s H d.target) := by
  have he : probe d t w l h ω s H L = draw L (integrand d t w l h ω s H) := rfl
  exact he.trans (congrArg (draw L) (funext (evaluate d t w l h ω s H)))

#print axioms evaluate
#print axioms marginal
end Dasef.Joint
