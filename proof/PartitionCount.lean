import PartitionIndex

/-! The falling factorial counts all tuples inducing a fixed partition,
including zero when the number of available IDs is too small. -/
noncomputable section
namespace Dasef.Partition
open Finset
open scoped Classical

variable {r : ℕ}

theorem multiplicity (B : ℕ) (p : Setoid (Fin r)) :
    (univ.filter fun g : Fin r → Fin B => Setoid.ker g = p).card =
      B.descFactorial (degree p) := by
  have he : (univ : Finset (Quotient p ↪ Fin B)).card = B.descFactorial (degree p) := by
    rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin]
    rfl
  rw [← he]
  symm
  refine card_bij (fun e _ i => e (Quotient.mk p i)) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _,Setoid.ext fun i j => ?_⟩
    change e (Quotient.mk p i) = e (Quotient.mk p j) ↔ p.r i j
    exact e.injective.eq_iff.trans Quotient.eq
  · intro e _ f _ h
    apply DFunLike.ext
    intro z
    obtain ⟨i,rfl⟩ := Quotient.exists_rep z
    exact congrFun h i
  · intro g hg
    have hp := (mem_filter.mp hg).2
    subst p
    let e : Quotient (Setoid.ker g) ↪ Fin B := ⟨Setoid.kerLift g, Setoid.kerLift_injective g⟩
    exact ⟨e,mem_univ _,rfl⟩

theorem count (r B : ℕ) :
    (∑ p : Setoid (Fin r), B.descFactorial (degree p)) = B^r := by
  have hm : ∀ g ∈ (univ : Finset (Fin r → Fin B)), Setoid.ker g ∈ univ := fun _ _ => mem_univ _
  have he := card_eq_sum_card_fiberwise hm
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
  exact (sum_congr rfl fun p _ => (multiplicity B p).symm).trans he.symm

#print axioms multiplicity
#print axioms count
end Dasef.Partition
