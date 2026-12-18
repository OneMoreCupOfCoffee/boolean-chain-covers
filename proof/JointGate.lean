import JointMeasure

/-! The observable at one target in a common draw. The same schedule,
start, marker orders and block completions are used for all tests. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Corner Gross
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (c : Setoid (Fin r))

def Gate (z : Shared.Universe K n c) (x : Word n r) (t : Fin r → Fin K) : Prop :=
  Mix.agree (Shared.index c) (Shared.surj c) t z.2.1 ∧
  ∀ j, ((Decode.rule p.s.reg x j).1,Decode.seed p.s.reg x j) =
       (block c z (j,t j),z.1.1.2 (j,t j))

def designate (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ) (o : Outcome p c) : Prop :=
  Gate p c o.1 x t ∧ Hit (plan p.s.reg c o.1 o.2.1) t (Decode.width T K n) l
    p.s.table o.1.1.1.2 (Shared.trajectory c o.1) x o.2.2

def prob (E : Outcome p c → Prop) := ∑ o, if E o then mass p c o else 0

theorem prob_nonneg (E : Outcome p c → Prop) : 0 ≤ prob p c E := by
  refine sum_nonneg fun o _ => ?_
  split
  · exact positive p c o
  · exact le_rfl

#print axioms prob_nonneg
end Dasef.Joint
