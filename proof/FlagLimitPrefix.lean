import FlagLimit

/-! A nested family extends to the prefixes of one permutation.
Chains.common_order lists sites in order, so we take its inverse
to obtain the site-to-position permutation used by Balance.prefixes. -/
noncomputable section
namespace Dasef.FlagLimit
open Finset
open scoped Classical

abbrev Chain (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

def Maximal (C : Chain n) : Prop :=
  Balance.nested C ∧ ∀ D : Chain n, Balance.nested D → C ⊆ D → D = C

theorem in_prefixes (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    A ∈ Balance.prefixes σ ↔ ∀ u, u ∈ A ↔ (σ u).val < A.card := by
  simp [Balance.prefixes]

theorem extend (C : Chain n) (h : Balance.nested C) :
    ∃ σ : Equiv.Perm (Fin n), C ⊆ Balance.prefixes σ := by
  obtain ⟨π,hπ⟩ := Chains.common_order C h
  refine ⟨π.symm,?_⟩
  intro A hA
  apply (in_prefixes π.symm A).mpr
  intro u
  conv_lhs => rw [← hπ A hA]
  simp [Chains.initial]

theorem maximal (σ : Equiv.Perm (Fin n)) : Maximal (Balance.prefixes σ) := by
  refine ⟨Balance.prefixes_nested σ,?_⟩
  intro D hD hsub
  refine Subset.antisymm ?_ hsub
  intro A hA
  let B := Chains.initial σ.symm A.card
  have hc : B.card = A.card :=
    Chains.initial_card _ (by simpa using A.card_le_univ)
  have hB : B ∈ Balance.prefixes σ := by
    refine (in_prefixes σ B).mpr fun u => ?_
    rw [hc]
    simp [B,Chains.initial]
  have he : A = B := by
    rcases hD A hA B (hsub hB) with h|h
    · exact eq_of_subset_of_card_le h hc.le
    · exact (eq_of_subset_of_card_le h hc.ge).symm
  exact he.symm ▸ hB

theorem maximal_iff (C : Chain n) :
    Maximal C ↔ ∃ σ : Equiv.Perm (Fin n), Balance.prefixes σ = C := by
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := extend C h.1
    exact ⟨σ,h.2 _ (Balance.prefixes_nested σ) hσ⟩
  rintro ⟨σ,rfl⟩
  exact maximal σ

#print axioms in_prefixes
#print axioms extend
#print axioms maximal
#print axioms maximal_iff
end Dasef.FlagLimit
