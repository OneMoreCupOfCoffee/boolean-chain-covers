import JointSymmetric
import JointReal
import JointGeometry

/-! The ordered codegree estimate is directed. After equalizing
the marginals, either direction gives exactly the same pair bound. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

variable (Q : Queries F c)

abbrev Trial := Outcome p c × (Node F c → Bool)

abbrev enumerate (Ω V : Type) [Fintype Ω] [Fintype V] :
    Fintype (Ω × (V → Bool)) := inferInstance

instance (priority := high) trialFintype : Fintype (Trial F c) :=
  enumerate (Outcome p c) (Node F c)

def chosen (w : Trial F c) (v : Node F c) := thinned (realHit F c Q) w v

theorem exclude_same (hl : 0 < length T K n) (u v : Node F c) (hne : u ≠ v)
    (he : u.val.1 = v.val.1) (w : Trial F c) : ¬ (chosen F c Q w u ∧ chosen F c Q w v) :=
  fun h => hne (unique_node F c Q w.1 h.1.1.1 hl u h.1.1.2 v h.2.1.2 he)

theorem equalize (hp : stock p) (hl : 0 < length T K n) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ v : Node F c, b ≤ prob p c (fun o => incident F c Q o v)) :
    ∃ ν : Trial F c → ℝ, (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w = 1) ∧
      (∀ v, chance ν (fun w => chosen F c Q w v) = b) ∧
      ∀ u v : Node F c, u ≠ v →
        chance ν (fun w => chosen F c Q w u ∧ chosen F c Q w v) ≤ coefficient r K n * b := by
  exact symmetric (Ω := Outcome p c) (V := Node F c) (r := r) (K := K) (mass p c) (positive p c) (total p c) (realHit F c Q) b hb
    (fun v => (hi v).trans_eq (real_eq F c Q v).symm)
    (coefficient r K n) (coefficient_nonneg r K n) (fun v => v.val.1)
    (exclude_same F c Q hl) (real_ordered F c Q hp)

theorem chosen_order (w : Trial F c) :
    ∃ π, ∀ v : Node F c, chosen F c Q w v →
      ∀ x, Central.member F v.val x → Prefix.covers π x := by
  by_cases ho : 0 < mass p c w.1
  · obtain ⟨π,h⟩ := witness F c Q w.1 ho
    exact ⟨π,fun v hv => h v hv.1.2⟩
  exact ⟨Equiv.refl _,fun _ hv => (ho hv.1.1).elim⟩

theorem chosen_cap (hl : 0 < length T K n) (w : Trial F c) :
    (univ.filter (chosen F c Q w)).card ≤ K ^ Partition.degree c := by
  by_cases ho : 0 < mass p c w.1
  · apply le_trans _ (cap F c Q w.1 ho hl)
    exact card_le_card fun _ hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1.2⟩
  have he : univ.filter (chosen F c Q w) = ∅ :=
    eq_empty_of_forall_notMem fun _ hv => ho (mem_filter.mp hv).2.1.1
  simp [he]

#print axioms exclude_same
#print axioms equalize
#print axioms chosen_order
#print axioms chosen_cap
end Dasef.Joint
