import JointNode
import JointMarkAverage
import JointCount

/-! Keep the geometric claims pointwise even at null outcomes by
declaring no incidences there before adding auxiliary thinning bits. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

variable (Q : Queries F c)

def realHit (o : Outcome p c) (v : Node F c) := 0 < mass p c o ∧ incident F c Q o v

theorem support_eq (E G : Outcome p c → Prop)
    (h : ∀ o, 0 < mass p c o → (E o ↔ G o)) :
    chance (mass p c) E = prob p c G := by
  refine sum_congr rfl fun o _ => ?_
  rcases (positive p c o).eq_or_lt with he|he
  · simp [← he]
  · simp only [h o he]

theorem real_eq (v : Node F c) :
    chance (mass p c) (fun o => realHit F c Q o v) =
      prob p c (fun o => incident F c Q o v) :=
  support_eq c _ _ (fun _ ho => and_iff_right ho)

theorem real_ordered (hp : stock p) (u v : Node F c) (j : Fin r)
    (hj : u.val.1 j < v.val.1 j) :
    chance (mass p c) (fun o => realHit F c Q o u ∧ realHit F c Q o v) ≤
      coefficient r K n * chance (mass p c) (fun o => realHit F c Q o u) := by
  have he := support_eq (p:=p) c (fun o => realHit F c Q o u ∧ realHit F c Q o v)
    (fun o => incident F c Q o u ∧ incident F c Q o v)
    (fun _ ho => and_congr (and_iff_right ho) (and_iff_right ho))
  rw [he,real_eq]
  exact designate_pair_le p c hp (Q u).x u.val.1 (Q u).l (Q v).x v.val.1 (Q v).l
    (Q u).good j hj

#print axioms support_eq
#print axioms real_eq
#print axioms real_ordered
end Dasef.Joint
