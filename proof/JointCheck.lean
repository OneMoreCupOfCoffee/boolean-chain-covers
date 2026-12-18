import JointStart
import JointEvent

/-! The per-word guards, including the relative rank guard, can be
checked in either set of coordinates. The marker marginal is the same. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

variable (y : Ω → Letter r)
omit [LinearOrder Ω] in
theorem ranks_iff (e : Compatible d y) :
    counts d t w l h y ↔ shape (retarget d y) t w l d.target := by
  have key (i : Index r K) :
      (mainView (retarget d y) d.target i).card = (band d t w l h i).k + prior t w l i := by
    have ht : (selected d i).card = (mainView (retarget d y) d.target i).card :=
      card_eq (e.bf i) (e.mainView_at d.target i)
    rw [← ht]
    exact (Nat.sub_add_cancel (h i).1).symm
  unfold counts shape
  apply forall_congr'
  intro i
  rw [key,observed_size d y e]
  omega

theorem marks_transfer {Z : Type} [Fintype Z] [DecidableEq Z] {f g : Z → ℕ}
    {X Y : ∀ z, Finset (Fin (f z))} {X' Y' : ∀ z, Finset (Fin (g z))}
    (u v : Z → ℕ) (he : f = g) (hx : HEq X X') (hy : HEq Y Y') :
    JointMark.probability f X Y u v = JointMark.probability g X' Y' u v := by
  subst g
  rw [eq_of_heq hx,eq_of_heq hy]

variable [Fintype A] [DecidableEq A] [AddCommGroup A] (H : Fin r → Fin K → A)

omit [LinearOrder Ω] in
theorem reprice_markers (e : Compatible d y) :
    follow (marks d t H) (past H t) (future H t) (markView d y) =
      JointMark.probability (retarget d y).mf (mlow (retarget d y))
        (markView (retarget d y) d.target) (pre H t) (post H t) := by
  have bridge (z : Tag r A) (u : List (Tag r A)) :
      @List.count _ (instBEqOfDecidableEq) z u = u.count z := by
    change List.countP (fun x => decide (x = z)) u = List.countP (fun x => x == z) u
    congr 1
    funext x
    by_cases he : x = z <;> simp [he]
  have he := JointMark.follow (marks d t H) (past H t) (future H t)
    (fun z => (bridge z _).trans (past_count H t z.1 z.2))
    (fun z => (bridge z _).trans (future_count H t z.1 z.2)) (markView d y)
  exact he.trans (marks_transfer (f:=d.mf) (g:=(retarget d y).mf)
    (X:=markView d y) (Y:=mlow d) (X':=mlow (retarget d y)) (Y':=markView (retarget d y) d.target)
    (pre H t) (post H t) e.mf_all (e.markView_eq y) (e.markView_eq d.target))

#print axioms ranks_iff
#print axioms marks_transfer
#print axioms reprice_markers
end Dasef.Joint
