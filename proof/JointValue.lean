import JointRead
import JointGate

/-! Marginalize the designation event in the common outcome space.
A mask is needed only on schedules contributing a nonzero local price. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Corner Gross
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (c : Setoid (Fin r))

variable (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ)

def value (z : Shared.Universe K n c) :=
  if Gate p c z x t then
    draw (initial p.s.reg c z (Fibre.initial p.s.start)) (fromStart p c x t l z)
  else 0

theorem value_nonneg (z : Shared.Universe K n c) : 0 ≤ value p c x t l z := by
  unfold value
  split
  · exact draw_nonneg _ _ fun y => cost_nonneg _ _ _ _ _ _ _ _
  · exact le_rfl

set_option maxHeartbeats 850000 in
theorem prob_eq :
    prob p c (designate p c x t l) = Shared.average c (value p c x t l) := by
  unfold prob Shared.average
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_sigma]
  by_cases h : Gate p c z x t
  · rw [value,ite_eq_left h,← Path.point_draw,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold fromStart cost
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [designate,h,true_and,mass,startMass,runMass,mul_ite,mul_zero]
  · simp only [value,designate,h,false_and,↓reduceIte,sum_const_zero,mul_zero]

theorem pay_le
    (hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l) :
    Shared.average (Shared.part p x) (Shared.test p x t l hv) ≤
      prob p (Shared.part p x) (designate p (Shared.part p x) x t l) := by
  rw [prob_eq]
  unfold Shared.average
  apply sum_le_sum
  intro z _
  refine mul_le_mul_of_nonneg_left ?_ (Mix.uniform_nonneg z)
  by_cases h : Shared.test p x t l hv z = 0
  · exact h.trans_le (value_nonneg p _ x t l z)
  have hg : Gate p (Shared.part p x) z x t :=
    ⟨synchronized p x t l hv z h,accepted_block p x t l hv z h⟩
  exact (read_price p x t l hv z h).trans_le (ite_eq_left hg).symm.le

#print axioms value_nonneg
#print axioms prob_eq
#print axioms pay_le
end Dasef.Joint
