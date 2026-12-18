import CornerGroup
import Mathlib.Data.Setoid.Basic

/-! Partitions are equivalence relations on the actual cut indices. A tuple
induces its kernel, and the quotient agrees with its range of used IDs. -/
noncomputable section
namespace Dasef.Partition
open Finset Corner
open scoped Classical

variable {r K : ℕ}

scoped instance enumeration (r : ℕ) : Fintype (Setoid (Fin r)) :=
  Fintype.ofInjective (fun p : Setoid (Fin r) => fun i j => decide (p.r i j)) (by
    intro p q e
    apply Setoid.ext
    intro i j
    have h : decide (p.r i j) = decide (q.r i j) := congrFun (congrFun e i) j
    by_cases ha : p.r i j <;> by_cases hb : q.r i j <;> simp [ha,hb] at h ⊢)

def degree (p : Setoid (Fin r)) := Fintype.card (Quotient p)

theorem degree_le (p : Setoid (Fin r)) : degree p ≤ r :=
  (Fintype.card_quotient_le p).trans_eq (Fintype.card_fin _)

theorem degree_eq (p : Setoid (Fin r)) : degree p = r ↔ p = ⊥ := by
  constructor
  · intro h
    have hc : Fintype.card (Fin r) = Fintype.card (Quotient p) :=
      (Fintype.card_fin _).trans h.symm
    have hi : Function.Injective (@Quotient.mk'' _ p) :=
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨Quotient.mk''_surjective,hc⟩).1
    exact (Setoid.ker_mk_eq p).symm.trans (Setoid.ker_eq_bot_iff.mpr hi)
  · rintro rfl
    exact (Fintype.card_congr Setoid.quotientBotEquiv).trans (Fintype.card_fin _)

theorem fewer {p : Setoid (Fin r)} (h : p ≠ ⊥) : degree p < r :=
  lt_of_le_of_ne (degree_le p) (mt (degree_eq p).mp h)

theorem range_degree {G : Type} (g : Fin r → G) [Fintype (Set.range g)] :
    degree (Setoid.ker g) = Fintype.card (Set.range g) :=
  Fintype.card_congr (Setoid.quotientKerEquivRange g)

theorem actual (g : Fin r → Corner.Group K) :
    Setoid.ker (classes g) = Setoid.ker g ∧
      degree (Setoid.ker g) = Fintype.card (Set.range g) := by
  refine ⟨Setoid.ext fun i j => ?_,range_degree g⟩
  change classes g i = classes g j ↔ g i = g j
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

#print axioms degree_le
#print axioms degree_eq
#print axioms fewer
#print axioms range_degree
#print axioms actual
end Dasef.Partition
