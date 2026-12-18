import SharedSeen

/-! The synchronized tuples of a world have exactly one independent
band index per class. Local histories are injective even away from them. -/
noncomputable section
namespace Dasef.Joint
open Layout
open scoped Classical
variable {r K n : ℕ} (c : Setoid (Fin r)) (z : Shared.Universe K n c)

abbrev Sync := {t : Fin r → Fin K // Mix.agree (Shared.index c) (Shared.surj c) t z.2.1}

def atClass (v : Quotient c → Fin K) :=
  History.t (Shared.index c) (Mix.extend (Shared.index c) (Shared.surj c) z.2.1) v

theorem at_leader (v : Quotient c → Fin K) (a : Quotient c) :
    Mix.now (Shared.index c) (Shared.surj c) (atClass c z v) a = v a := by
  unfold Mix.now atClass History.t
  rw [Mix.identity, Schedule.leader_class (Shared.index c) (Shared.surj c) a]
  rfl

theorem at_agree (v : Quotient c → Fin K) :
    Mix.agree (Shared.index c) (Shared.surj c) (atClass c z v) z.2.1 := by
  apply (Mix.agree_iff _ _ _ _).mpr
  intro j
  rw [at_leader]
  exact History.sync_t _ _ _ _

def syncEquiv : Sync c z ≃ (Quotient c → Fin K) where
  toFun t := Mix.now (Shared.index c) (Shared.surj c) t.val
  invFun v := ⟨atClass c z v,at_agree c z v⟩
  left_inv t := by
    apply Subtype.ext
    funext j
    exact (Equiv.symm_apply_eq _).mpr (((Mix.agree_iff _ _ _ _).mp t.property j).symm)
  right_inv v := funext (at_leader c z v)

theorem synchronized_count : Fintype.card (Sync c z) = K ^ Fintype.card (Quotient c) := by
  rw [Fintype.card_congr (syncEquiv c z),Fintype.card_fun,Fintype.card_fin]

variable [NeZero (Stamp.modulus r K n)]

theorem marker_injective (j : Fin r) : Function.Injective (Shared.trajectory c z j) := by
  intro k b he
  have hv := (Decode.codec r K n).injective he
  have hw := z.2.2.injective (congrArg Prod.fst hv)
  exact (Mix.extend (Shared.index c) (Shared.surj c) z.2.1 j).injective (congrArg Prod.snd hw)

theorem marker_ne (t u : Fin r → Fin K) (j : Fin r) (h : t j ≠ u j) :
    History.view (Shared.trajectory c z) t j ≠ History.view (Shared.trajectory c z) u j :=
  (marker_injective c z j).ne h

theorem view_injective :
    Function.Injective (History.view (Shared.trajectory c z)) := by
  intro t u h
  funext j
  exact marker_injective c z j (congrFun h j)

#print axioms at_leader
#print axioms at_agree
#print axioms synchronized_count
#print axioms marker_injective
#print axioms marker_ne
#print axioms view_injective
end Dasef.Joint
