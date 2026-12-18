import JointTransfer
import JointProbe
import JointSitesView
import JointSitesOrient

/-! A successful target request determines exactly the geometry that
is available before any target has been specified. The only data used
to make the common draw are the initial plan, width, seed and table. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

variable (y : Ω → Letter r)

def counts := ∀ i, (mainView d y i).card = (band d t w l h i).k

omit [LinearOrder Ω] in
theorem observed_size (e : Compatible d y) (i : Index r K) :
    (mainView d y i).card = (selected (retarget d y) i).card :=
  card_eq (e.bf i) (e.mainView_at y i)

omit [LinearOrder Ω] in
theorem can_start (e : Compatible d y) (hc : counts d t w l h y) :
    allowed (retarget d y) w := by
  intro i
  rw [← observed_size d y e i,hc i,← e.bf i]
  exact (band d t w l h i).feasible

theorem reconstruct (e : Compatible d y) (hc : counts d t w l h y) :
    clear (required d t w l h ω s) = startBlocks (retarget d y) w ω s := by
  funext i
  have hh : (band d t w l h i).k = (selected (retarget d y) i).card :=
    (hc i).symm.trans (observed_size d y e i)
  exact (from_band (band d t w l h i) (Orient.orders d i ω (s i))).symm.trans
    (kernel_eq (e.bf i) hh (e.orders i ω (s i)))

theorem reprice_blocks (e : Compatible d y) (hc : counts d t w l h y) :
    tileDraw (required d t w l h ω s) t (selected d) (mainView d y) =
      blockProb (startBlocks (retarget d y) w ω s) t (mainView (retarget d y) d.target) :=
  match_sample (required d t w l h ω s) (startBlocks (retarget d y) w ω s) t (selected d)
    (mainView d y) (mainView (retarget d y) d.target) hc (reconstruct d t w l h ω s y e hc) (e.mainView_eq d.target)

#print axioms observed_size
#print axioms can_start
#print axioms reconstruct
#print axioms reprice_blocks
end Dasef.Joint
