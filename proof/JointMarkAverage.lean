import JointGate
import JointMarkStock

/-! Integrate over the actual common schedule and starting word. The first
gate is constant on each such slice. The second gate can only remove hits. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Corner Gross
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (c : Setoid (Fin r))

private def sliceProb (z : Shared.Universe K n c) (a : Word n r)
    (E : Outcome p c → Prop) :=
  ∑ q : WorldAt p c z a, if E ⟨z,a,q⟩ then runMass p c z a q else 0

private theorem iterated (E : Outcome p c → Prop) :
    prob p c E = ∑ z, Mix.uniformWeight (Shared.Universe K n c) z *
      ∑ a, startMass p c z a * sliceProb p c z a E := by
  unfold prob
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sliceProb,mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : E ⟨z,a,q⟩
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]

theorem designate_pair_le (hp : stock p) (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ)
    (y : Word n r) (u : Fin r → Fin K) (m : Fin r → ℕ)
    (hx : x ∉ exceptions p.s) (j : Fin r) (hj : t j < u j) :
    prob p c (fun o => designate p c x t l o ∧ designate p c y u m o) ≤
      coefficient r K n * prob p c (designate p c x t l) := by
  rw [iterated,iterated,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (coefficient r K n)]
  refine mul_le_mul_of_nonneg_left ?_ (Mix.uniform_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm (coefficient r K n)]
  refine mul_le_mul_of_nonneg_left ?_ (Block.point_nonneg _ _)
  by_cases hg : Gate p c z x t
  · simp only [sliceProb,designate,hg,true_and]
    refine le_trans ?_ (cost_pair_stock p hp (plan p.s.reg c z a) t (Decode.width T K n)
      l p.s.table z.1.1.2 (Shared.trajectory c z) x u m y rfl hx j hj)
    refine sum_le_sum fun q _ => ?_
    split
    next hh =>
      rw [ite_eq_left (And.intro hh.1 hh.2.2)]
      exact le_rfl
    next =>
      split
      · exact run_nonneg p c z a q
      · exact le_rfl
  · simp [sliceProb,designate,hg]

#print axioms designate_pair_le
end Dasef.Joint
