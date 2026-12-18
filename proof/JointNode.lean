import CentralFinal
import PartitionIndex
import JointGate

/-! The vertices of one partition are actual live tiles. A query is
fixed before seeing an outcome. Only the chosen member must be regular. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

abbrev Node := {a : Central.Tile F // Central.live F a ∧ Setoid.ker (Central.tuple F a) = c}

instance nodeFintype : Fintype (Node F c) := by
  unfold Node
  infer_instance

structure Query (v : Node F c) where
  x : Word n r
  mem : Central.member F v.val x
  good : x ∉ exceptions p.s
  l : Fin r → ℕ
  rank : ∀ j, Fibre.initial (Layers.tally x) j = Central.origin p v.val.1 j + l j

abbrev Queries := ∀ v : Node F c, Query F c v

def incident (Q : Queries F c) (o : Outcome p c) (v : Node F c) :=
  designate p c (Q v).x v.val.1 (Q v).l o

omit [NeZero K] in
theorem dimension (v : Node F c) : Central.degree F v.val = Partition.degree c :=
  (Partition.range_degree (Central.tuple F v.val)).symm.trans (congrArg Partition.degree v.property.2)

theorem floor_nonneg (r K n d : ℕ) {δ : ℝ} (hd : δ ≤ 1) :
    0 ≤ Central.bound r K n d δ := by
  unfold Central.bound Retain.main
  exact mul_nonneg (sub_nonneg.mpr hd) (by positivity)

#print axioms dimension
#print axioms floor_nonneg
end Dasef.Joint
