import OrientTable
import ChainPrefix
import MarkerPath
import Mathlib.Data.Finset.Sort

/-! A single uniform order on the physical sites supplies the whole sequence of
smaller-letter sets. Omit sites already in the starting set. After exhaustion
the set stays full. Success of the requested draw is a separate condition. -/

noncomputable section
namespace Dasef.JointMark
open Finset

abbrev Order (f : ℕ) := Equiv.Perm (Fin f)
variable {f : ℕ}

def weight (_π : Order f) : ℝ := 1 / (Fintype.card (Order f) : ℝ)

theorem weight_nonneg (π : Order f) : 0 ≤ weight π :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem weight_total (f : ℕ) : (∑ π : Order f, weight π) = 1 := by
  have h : (Fintype.card (Order f) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold weight
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self h]

def free (X : Finset (Fin f)) : Fin (f - X.card) ↪ Fin f :=
  ((univ \ X).orderEmbOfFin (by rw [card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin])).toEmbedding

theorem free_mem (X : Finset (Fin f)) (j : Fin (f - X.card)) : free X j ∉ X :=
  (mem_sdiff.mp (orderEmbOfFin_mem (univ \ X) _ j)).2

def order (X : Finset (Fin f)) (π : Order f) : Order (f - X.card) :=
  (Orient.ranks ((free X).trans π.toEmbedding)).symm

def extend (X : Finset (Fin f)) (S : Finset (Fin (f - X.card))) :=
  X ∪ S.map (free X)

theorem extend_card (X : Finset (Fin f)) (S : Finset (Fin (f - X.card))) :
    (extend X S).card = X.card + S.card := by
  have hd : Disjoint X (S.map (free X)) := by
    refine disjoint_left.mpr fun j hj hm => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.mp hm
    exact free_mem X i hj
  rw [extend, card_union_of_disjoint hd, card_map]

def state (X : Finset (Fin f)) (π : Order f) (k : ℕ) :=
  extend X (Chains.initial (order X π) k)

theorem start (X : Finset (Fin f)) (π : Order f) : state X π 0 = X := by
  simp [state, extend, Chains.initial]

theorem mono (X : Finset (Fin f)) (π : Order f) {k l : ℕ} (h : k ≤ l) :
    state X π k ⊆ state X π l := by
  apply union_subset_union (Subset.refl X)
  apply map_subset_map.mpr
  apply map_subset_map.mpr
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩

theorem card (X : Finset (Fin f)) (π : Order f) (k : ℕ) :
    (state X π k).card = min f (X.card + k) := by
  have h : X.card ≤ f := by simpa using card_le_univ X
  rw [state, extend_card, Chains.initial, card_map, Fin.card_filter_val_lt]
  omega

theorem step (X : Finset (Fin f)) (π : Order f) {k : ℕ} (h : X.card + k < f) :
    ∃ j, j ∉ state X π k ∧ state X π (k+1) = insert j (state X π k) := by
  let i : Fin (f - X.card) := ⟨k, by omega⟩
  obtain ⟨hn, he⟩ := Chains.initial_step (order X π) i
  refine ⟨free X (order X π i), ?_, ?_⟩
  · simp only [state, extend, mem_union, free_mem, mem_map', false_or]
    exact hn
  · change extend X (Chains.initial _ (i.val + 1)) = insert _ (extend X _)
    rw [he, extend, map_insert, extend, union_insert]

#print axioms weight_nonneg
#print axioms weight_total
#print axioms free_mem
#print axioms extend_card
#print axioms start
#print axioms mono
#print axioms card
#print axioms step
end Dasef.JointMark
