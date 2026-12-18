import Packing

/-! Uniform law of the earlier packing, including the effect of fixing
the permutations of the current slots. -/
noncomputable section
namespace Dasef.Packing
open Finset Layout Schedule Realization Projection Restriction
open scoped Classical

theorem pairs {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    mean (fun x => mean (fun y => f (x,y))) = mean f := by
  rw [mean, mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [mean, ← sum_div, div_div, mul_comm (Fintype.card Y : ℝ)]

/-- A uniform table restricted to distinct coordinates is again uniform. -/
theorem restrict_table {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] [Nonempty X]
    (e : I ↪ J) (F : (I → X) → ℝ) :
    mean (fun u : J → X => F (fun i => u (e i))) = mean F := by
  let E := (Equiv.arrowCongr (Restriction.split e).symm (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow I (Pinned.Free e) X)
  have hp (u : I → X) : mean (fun _ : Pinned.Free e → X => F u) = F u := by
    have hn : (Fintype.card (Pinned.Free e → X) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]
  refine (mean_equiv E (fun p => F p.1)).trans ?_
  rw [← pairs]
  simp only [hp]

variable {r K : ℕ} {C G : Type} [Fintype C]
  (cls : Fin r → C) (sync : Fin r → Equiv.Perm (Fin K)) (pinT : C → Fin K)
  (t : Fin r → Fin K) (hc : Function.Surjective cls)

def leaderIndex (s : FreeSlot pinT) : Index r K :=
  (leader cls hc s.val.1, (sync (leader cls hc s.val.1)).symm s.val.2)

omit [Fintype C] in
theorem leader_slot (s : FreeSlot pinT) :
    let i := leaderIndex cls sync pinT hc s
    (cls i.1, sync i.1 i.2) = s.val := by
  simp only [leaderIndex, leader_class, Equiv.apply_symm_apply]

def leaders : FreeSlot pinT ↪ Index r K where
  toFun := leaderIndex cls sync pinT hc
  inj' s v he := Subtype.ext ((leader_slot cls sync pinT hc s).symm.trans
    ((congrArg (fun i : Index r K => (cls i.1,sync i.1 i.2)) he).trans
      (leader_slot cls sync pinT hc v)))

omit [Fintype C] in
theorem leader_free (ht : ∀ j, sync j (t j) = pinT (cls j)) (s : FreeSlot pinT) :
    let i := leaders cls sync pinT hc s
    i.2 ≠ t i.1 := by
  intro i hi
  apply s.property
  refine ⟨cls i.1, ?_⟩
  change (cls i.1, pinT (cls i.1)) = s.val
  rw [← ht, ← hi]
  exact leader_slot cls sync pinT hc s

def keep (fixed : Fin r → Equiv.Perm (Fin r)) (u : Index r K → Equiv.Perm (Fin r))
    (i : Index r K) := if i.2 = t i.1 then fixed i.1 else u i

variable [Fintype G] [DecidableEq G] (pinned : C ↪ G)

/-- The whole assignment has the joint uniform law. The observable can
depend on all the placements simultaneously. -/
theorem uniform_assignment (ht : ∀ j, sync j (t j) = pinT (cls j))
    (fixed : Fin r → Equiv.Perm (Fin r))
    (F : Assignment (Pinned.Free pinned) (Fin r) (Member cls sync pinT t) → ℝ) :
    mean (fun free : FreeSlot pinT ↪ Pinned.Free pinned =>
      mean fun u : Index r K → Equiv.Perm (Fin r) =>
        F (assignment cls sync pinT t hc (keep t fixed u) pinned free)) = mean F := by
  rw [← pairs F]
  congr 1
  funext free
  refine Eq.trans ?_ (mixed_slots (slots cls sync pinT t) (fun y => F (free,y)))
  refine Eq.trans ?_ (restrict_table (leaders cls sync pinT hc)
    (fun v : FreeSlot pinT → Equiv.Perm (Fin r) =>
      F (free, fun i => (slots cls sync pinT t i).trans (v i).toEmbedding)))
  congr 1
  funext u
  apply congrArg F
  apply Prod.ext
  · rfl
  · funext i
    change (slots cls sync pinT t i).trans
        (keep t fixed u (leaders cls sync pinT hc i)).toEmbedding = _
    rw [keep, ite_eq_right (leader_free cls sync pinT t hc ht i)]

#print axioms pairs
#print axioms restrict_table
#print axioms leader_slot
#print axioms leader_free
#print axioms uniform_assignment
end Dasef.Packing
