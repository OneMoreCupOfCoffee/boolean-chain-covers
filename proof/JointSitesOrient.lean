import JointSitesEnum
import OrientSelection

/-! The site embeddings themselves agree under retargeting. Thus the
actual orientation tables, for every seed and slot, agree as well. -/
noncomputable section
namespace Dasef.Joint
open Layout Words Realization

variable {Ω G R A : Type} {f g n r K : ℕ}

theorem embedding_heq (h : f = g) {u : Fin f ↪ Ω} {v : Fin g ↪ Ω}
    (hs : ∀ i, u i = v (Fin.cast h i)) : HEq u v := by
  subst g
  exact heq_of_eq (Function.Embedding.ext hs)

section Rank
variable [LinearOrder Ω] {u : Fin f ↪ Ω} {v : Fin g ↪ Ω}
    (h : f = g) (he : HEq u v)

include h he in
theorem ranks_heq (π : Equiv.Perm Ω) :
    HEq (Orient.ranks (u.trans π.toEmbedding)) (Orient.ranks (v.trans π.toEmbedding)) := by
  subst g
  rw [eq_of_heq he]

include h he in
theorem observe_heq {Key : Type} (key : Key) :
    HEq (Orient.observe (n := n) key u) (Orient.observe (n := n) key v) := by
  subst g
  rw [eq_of_heq he]

end Rank

namespace Compatible
variable [Fintype Ω] {d : Plan Ω (Index r K) G R A r}
    {y : Ω → Letter r} (e : Compatible d y)
include e

theorem sites (i : Index r K) :
    HEq (Orient.sites d i) (Orient.sites (retarget d y) i) :=
  embedding_heq (e.bf i) (e.block_site i)

theorem sites_all : HEq (Orient.sites d) (Orient.sites (retarget d y)) :=
  family_heq (B := fun f => Fin f ↪ Ω) e.bf_all e.sites

variable [LinearOrder Ω]

theorem orders (i : Index r K) (ω : Orient.Entries Ω G R r n) (s : Fin n) :
    HEq (Orient.orders d i ω s) (Orient.orders (retarget d y) i ω s) :=
  ranks_heq (e.bf i) (e.sites i) (ω s (d.block i,d.cut i))

theorem orders_at (i : Index r K) :
    HEq (Orient.orders (n := n) d i) (Orient.orders (n := n) (retarget d y) i) :=
  observe_heq (n := n) (e.bf i) (e.sites i) (d.block i,d.cut i)

theorem orders_all :
    HEq (Orient.orders (n := n) d) (Orient.orders (n := n) (retarget d y)) :=
  family_heq (B := fun f => Orient.Entries Ω G R r n → Fin n → Equiv.Perm (Fin f))
    e.bf_all (e.orders_at (n := n))

end Compatible

#print axioms embedding_heq
#print axioms ranks_heq
#print axioms observe_heq
#print axioms Compatible.sites
#print axioms Compatible.sites_all
#print axioms Compatible.orders
#print axioms Compatible.orders_at
#print axioms Compatible.orders_all
end Dasef.Joint
