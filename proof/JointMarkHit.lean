import JointMarkBound
import JointEvent

/-! Two actual hit tests at a fixed starting plan and schedule. Keeping the
first block condition costs exactly its original weight. Further restrictions
from the second hit can only lower the mass. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)
    [Fintype A] [DecidableEq A] [AddCommGroup A] (H : Fin r → Fin K → A)
    (x : Ω → Letter r) (u : Fin r → Fin K) (m : Fin r → ℕ) (y : Ω → Letter r)

def pairCost :=
  ∑ q, if Hit d t w l ω s H x q ∧ Hit d u w m ω s H y q then density d w ω s q else 0

theorem pairCost_comm :
    pairCost d t w l ω s H x u m y = pairCost d u w m ω s H y t l x := by
  unfold pairCost
  refine sum_congr rfl fun q _ => ?_
  simp only [and_comm]

omit [AddCommGroup A] in
private theorem reorder (F : Run d w ω s → ℝ) :
    ∑ q, F q = ∑ c, ∑ π, F (π,c) := by
  rw [Fintype.sum_prod_type,sum_comm]

theorem cost_pair_le (z : Tag r A) (hz : pre H t z < pre H u z) :
    pairCost d t w l ω s H x u m y ≤
      ((pre H u z - pre H t z : ℕ) : ℝ) / ((d.mf z - (markView d x z).card : ℕ) : ℝ) *
        cost d t w l ω s H x := by
  unfold pairCost cost
  rw [reorder d w ω s,reorder d w ω s,mul_sum]
  refine sum_le_sum fun c _ => ?_
  let B := startBlocks d w ω s
  by_cases h : Compatible d x ∧ allowed d w ∧ shape d t w l x ∧ asks B t (mainView d x) c.1
  · have hfirst :
        (∑ π, if Hit d t w l ω s H x (π,c) then density d w ω s (π,c) else 0) =
          JointMark.probability d.mf (mlow d) (markView d x) (pre H t) (post H t) *
            weight B c := by
      rw [JointMark.probability_reaches,sum_mul]
      refine sum_congr rfl fun π _ => ?_
      split
      next hh => rw [ite_eq_left hh.markers]; rfl
      next hh =>
        rw [ite_eq_right (fun hm => hh ⟨h.1,h.2.1,h.2.2.1,hm,h.2.2.2⟩),zero_mul]
    rw [hfirst,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (JointMark.pair_le d.mf (mlow d) (markView d x) (markView d y)
        (pre H t) (post H t) (pre H u) (post H u) z hz) (weight_nonneg B c))
    rw [JointMark.pair,sum_mul]
    refine sum_le_sum fun π _ => ?_
    split
    next hh =>
      rw [ite_eq_left (And.intro hh.1.markers hh.2.markers)]
      exact le_rfl
    next =>
      split
      · exact mul_nonneg (JointMark.mass_nonneg π) (weight_nonneg B c)
      · rw [zero_mul]
  · have hn (π : JointMark.World d.mf) : ¬ Hit d t w l ω s H x (π,c) :=
      fun hh => h ⟨hh.fits,hh.ready,hh.size,hh.blocks⟩
    simp [hn]

#print axioms pairCost_comm
#print axioms cost_pair_le
end Dasef.Joint
