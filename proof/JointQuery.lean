import JointNode
import JointValue

/-! Select the physical member and its actual offsets before sampling.
All vertices of one partition clear the same probability floor. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

theorem at_partition (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ)
    (hv : ∀ a, Realization.valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l)
    (he : Shared.part p x = c) :
    Shared.average (Shared.part p x) (Shared.test p x t l hv) ≤
      prob p c (designate p c x t l) := by
  subst c
  exact pay_le p x t l hv

theorem queries {δ : ℝ} {P : Finset (Equiv.Perm (Fin n))} (h : Central.Estimate F δ P) :
    ∃ Q : Queries F c, ∀ v : Node F c, Central.bound r K n (Partition.degree c) δ ≤
      prob p c (fun o => incident F c Q o v) := by
  have hh (v : Node F c) : ∃ q : Query F c v,
      Central.bound r K n (Partition.degree c) δ ≤ prob p c (designate p c q.x v.val.1 q.l) := by
    obtain ⟨x,hx,hg⟩ := v.property.1.2
    obtain ⟨hk,l,_,hr,hv,_,_,hb⟩ := h.law v.val v.property.1 x hx hg
    refine ⟨⟨x,hx,hg,l,hr⟩,?_⟩
    rw [← dimension F c v]
    exact hb.trans (at_partition c x v.val.1 l hv (hk.trans v.property.2))
  choose Q hQ using hh
  exact ⟨Q,hQ⟩

#print axioms at_partition
#print axioms queries
end Dasef.Joint
