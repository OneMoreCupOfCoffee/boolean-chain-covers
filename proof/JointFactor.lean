import JointEvent

/-! The joint law is a product at fixed initial word. Rejection
from any of the start checks costs zero without renormalization. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

variable [Fintype A] [DecidableEq A] [AddCommGroup A] (H : Fin r → Fin K → A)
    (x : Ω → Letter r)

theorem cost_product (e : Compatible d x) (hr : allowed d w) (hc : shape d t w l x) :
    cost d t w l ω s H x =
      JointMark.probability d.mf (mlow d) (markView d x) (pre H t) (post H t) *
      blockProb (startBlocks d w ω s) t (mainView d x) := by
  unfold cost JointMark.probability blockProb
  rw [Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : Hit d t w l ω s H x (u,v)
  · rw [ite_eq_left h]
    rw [ite_eq_left h.markers,ite_eq_left h.blocks,mul_one]
    rfl
  rw [ite_eq_right h]
  split
  · rename_i hm
    split
    · rename_i hb
      exact (h ⟨e,hr,hc,hm,hb⟩).elim
    · rw [mul_zero,mul_zero]
  · rw [zero_mul]

theorem cost_zero (hh : ¬ (Compatible d x ∧ shape d t w l x)) :
    cost d t w l ω s H x = 0 := by
  apply sum_eq_zero
  intro q _
  exact ite_eq_right fun hc => hh ⟨hc.fits,hc.size⟩

#print axioms cost_product
#print axioms cost_zero
end Dasef.Joint
