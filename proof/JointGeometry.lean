import JointNode
import JointAlignment

/-! The real hyperedges have a common witnessing permutation. Injectivity
at each coordinate tuple excludes distinct hits with identical tuples. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

variable (Q : Queries F c) (o : Outcome p c) (ho : 0 < mass p c o)

omit [NeZero K] in
theorem incident_hit (v : Node F c) (hv : incident F c Q o v) :
    tileHit F (plan p.s.reg c o.1 o.2.1) o.1.1.1.2 (Shared.trajectory c o.1) o.2.2 v.val :=
  aligned F c v.val (Q v).x (Q v).mem (Q v).l (Q v).rank o hv

include ho in
theorem witness :
    ∃ π, ∀ v : Node F c, incident F c Q o v →
      ∀ x, Central.member F v.val x → Prefix.covers π x := by
  obtain ⟨π,hπ⟩ := tile_order F (plan p.s.reg c o.1 o.2.1) o.1.1.1.2
    (Shared.trajectory c o.1) o.2.2 rfl (fun _ => rfl) (useful p c o ho).2
  exact ⟨π,fun v hv => hπ v.val (incident_hit F c Q o v hv)⟩

include ho in
theorem unique_node (hl : 0 < length T K n)
    (v : Node F c) (hv : incident F c Q o v)
    (u : Node F c) (hu : incident F c Q o u) (he : v.val.1 = u.val.1) : v = u :=
  Subtype.ext (tile_unique F (plan p.s.reg c o.1 o.2.1) o.1.1.1.2
    (Shared.trajectory c o.1) o.2.2 rfl (fun _ => rfl) (useful p c o ho).2 hl
    v.val (incident_hit F c Q o v hv) u.val (incident_hit F c Q o u hu) he)

include ho in
theorem cap (hl : 0 < length T K n) :
    (univ.filter (incident F c Q o)).card ≤ K ^ Partition.degree c := by
  let E := univ.filter (incident F c Q o)
  let f : E → Sync c o.1 := fun v => ⟨v.val.val.1,(mem_filter.mp v.property).2.1.1⟩
  have hin : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact unique_node F c Q o ho hl u.val (mem_filter.mp u.property).2
      v.val (mem_filter.mp v.property).2 (congrArg Subtype.val he)
  exact (Fintype.card_coe E).symm.trans_le
    ((Fintype.card_le_of_injective f hin).trans_eq (synchronized_count c o.1))

#print axioms incident_hit
#print axioms witness
#print axioms unique_node
#print axioms cap
end Dasef.Joint
