import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-! # A symmetric saturated chain decomposition of every finite Boolean cube

The decomposition is constructed by induction on a finite ground set.
Adding a new site splits each old chain into one long chain and, if there
are enough sets, one short chain. The rank intervals record saturation.
-/

namespace Dasef.Chains
open Finset

variable {α : Type}

/-- A label defines one chain by its fiber on subsets of S. Unused labels
are harmless. A realized label of low rank r has all ranks from r through
S.card - r and exactly one member at each such rank. -/
structure SCD (S : Finset α) where
  Label : Type
  owner : Finset α → Label
  low : Label → ℕ
  bounds : ∀ A ⊆ S, low (owner A) ≤ A.card ∧ A.card + low (owner A) ≤ S.card
  level : ∀ A ⊆ S, ∀ t, low (owner A) ≤ t → t + low (owner A) ≤ S.card →
    ∃ B ⊆ S, B.card = t ∧ owner B = owner A
  nested : ∀ A ⊆ S, ∀ B ⊆ S, owner A = owner B → A.card ≤ B.card → A ⊆ B

namespace SCD

variable {S : Finset α} (D : SCD S)

theorem rank_unique {A B : Finset α} (ha : A ⊆ S) (hb : B ⊆ S)
    (hc : D.owner A = D.owner B) (hr : A.card = B.card) : A = B :=
  eq_of_subset_of_card_le (D.nested A ha B hb hc hr.le) hr.ge

def base : SCD (∅ : Finset α) where
  Label := Unit
  owner _ := ()
  low _ := 0
  bounds A h := ⟨Nat.zero_le _, by simpa using card_le_card h⟩
  level _ _ t _ ht := ⟨∅, Subset.rfl, by simpa [eq_comm] using ht, rfl⟩
  nested _ ha _ _ _ _ := ha.trans (empty_subset _)

variable [DecidableEq α]

/-- Consecutive members differ by adding exactly one site. -/
theorem adjacent {A B : Finset α} (ha : A ⊆ S) (hb : B ⊆ S)
    (hc : D.owner A = D.owner B) (hr : B.card = A.card + 1) :
    ∃ x ∈ S, x ∉ A ∧ B = insert x A := by
  have h := D.nested A ha B hb hc (by omega)
  have hp : 0 < (B \ A).card := by rw [card_sdiff_of_subset h]; omega
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hB,hA⟩ := mem_sdiff.mp hx
  refine ⟨x,hb hB,hA,(eq_of_subset_of_card_le (insert_subset hB h) ?_).symm⟩
  rw [card_insert_of_notMem hA, hr]

/-- The label 1 is assigned to copies containing x below the old top.
The old top with x added goes on the long chain, labeled 0. -/
private def tag (x : α) (A : Finset α) : ℕ :=
  if x ∈ A ∧ (A.erase x).card + D.low (D.owner (A.erase x)) < S.card then 1 else 0

private theorem add_bounds (x : α) (A : Finset α) (ha : A ⊆ insert x S) :
    D.low (D.owner (A.erase x)) + D.tag x A ≤ A.card ∧
    A.card + (D.low (D.owner (A.erase x)) + D.tag x A) ≤ S.card + 1 := by
  have h := D.bounds _ (subset_insert_iff.mp ha)
  unfold tag
  split
  next hshort =>
    have hsize := card_erase_add_one hshort.1
    omega
  next =>
    have hlo : (A.erase x).card ≤ A.card := card_erase_le
    have hup : A.card - 1 ≤ (A.erase x).card := pred_card_le_card_erase
    omega

private theorem add_level {x : α} (hx : x ∉ S) (A : Finset α) (ha : A ⊆ insert x S)
    (t : ℕ) (hl : D.low (D.owner (A.erase x)) + D.tag x A ≤ t)
    (hu : t + (D.low (D.owner (A.erase x)) + D.tag x A) ≤ S.card + 1) :
    ∃ B ⊆ insert x S, B.card = t ∧
      (D.owner (B.erase x), D.tag x B) = (D.owner (A.erase x), D.tag x A) := by
  have he := subset_insert_iff.mp ha
  have hb := D.bounds _ he
  by_cases short : x ∈ A ∧ (A.erase x).card + D.low (D.owner (A.erase x)) < S.card
  · have h1 : D.tag x A = 1 := ite_eq_left short
    obtain ⟨B,hB,hr,ho⟩ := D.level _ he (t-1) (by omega) (by omega)
    have hxb : x ∉ B := fun h => hx (hB h)
    refine ⟨insert x B, insert_subset_insert _ hB, ?_, ?_⟩
    · rw [card_insert_of_notMem hxb, hr]; omega
    · rw [h1]
      have lt : B.card + D.low (D.owner (A.erase x)) < S.card := by omega
      simp [tag, erase_insert hxb, ho, lt]
  · have h0 : D.tag x A = 0 := ite_eq_right short
    by_cases fit : t + D.low (D.owner (A.erase x)) ≤ S.card
    · obtain ⟨B,hB,hr,ho⟩ := D.level _ he t (by omega) fit
      have hxb : x ∉ B := fun h => hx (hB h)
      refine ⟨B,hB.trans (subset_insert _ _),hr,?_⟩
      rw [h0]
      simp [tag, hxb, ho]
    · obtain ⟨B,hB,hr,ho⟩ := D.level _ he (t-1) (by omega) (by omega)
      have hxb : x ∉ B := fun h => hx (hB h)
      refine ⟨insert x B, insert_subset_insert _ hB, ?_, ?_⟩
      · rw [card_insert_of_notMem hxb, hr]; omega
      · rw [h0]
        have top : B.card + D.low (D.owner (A.erase x)) = S.card := by omega
        simp [tag, erase_insert hxb, ho, top]

private theorem add_nested (x : α) (A : Finset α) (ha : A ⊆ insert x S)
    (B : Finset α) (hb : B ⊆ insert x S)
    (he : (D.owner (A.erase x), D.tag x A) = (D.owner (B.erase x), D.tag x B))
    (hr : A.card ≤ B.card) : A ⊆ B := by
  obtain ⟨ho, ht⟩ := Prod.mk.inj he
  have hA := subset_insert_iff.mp ha
  have hB := subset_insert_iff.mp hb
  have ua := (D.bounds _ hA).2
  have ub := (D.bounds _ hB).2
  rw [ho] at ua
  unfold tag at ht
  rw [ho] at ht
  have ord : (A.erase x).card ≤ (B.erase x).card ∧ (x ∈ A → x ∈ B) := by
    by_cases xa : x ∈ A
    · by_cases xb : x ∈ B
      · exact ⟨by rw [card_erase_of_mem xa, card_erase_of_mem xb]; omega, fun _ => xb⟩
      · have top : ¬ (A.erase x).card + D.low (D.owner (B.erase x)) < S.card := by
          intro lower
          simp only [xa, xb, lower, true_and, false_and, ite_true, ite_false] at ht
          omega
        have ca := card_erase_add_one xa
        have cb : (B.erase x).card = B.card := by rw [erase_eq_of_notMem xb]
        omega
    · refine ⟨?_, fun h => (xa h).elim⟩
      by_cases xb : x ∈ B
      · have top : ¬ (B.erase x).card + D.low (D.owner (B.erase x)) < S.card := by
          intro lower
          simp only [xa, xb, lower, true_and, false_and, ite_true, ite_false] at ht
          omega
        omega
      · rw [erase_eq_of_notMem xa, erase_eq_of_notMem xb]
        exact hr
  have sub := D.nested _ hA _ hB ho ord.1
  intro y hy
  by_cases eq : y = x
  · subst y; exact ord.2 hy
  exact (mem_erase.mp (sub (mem_erase.mpr ⟨eq,hy⟩))).2

/-- Induction step on the ground set, including singleton chains. -/
def add {x : α} (hx : x ∉ S) : SCD (insert x S) where
  Label := D.Label × ℕ
  owner A := (D.owner (A.erase x), D.tag x A)
  low i := D.low i.1 + i.2
  bounds A ha := by
    rw [card_insert_of_notMem hx]
    exact D.add_bounds x A ha
  level A ha t hl hu := by
    rw [card_insert_of_notMem hx] at hu
    exact D.add_level hx A ha t hl hu
  nested A ha B hb he hr := D.add_nested x A ha B hb he hr

end SCD

theorem scd_exists (S : Finset α) : Nonempty (SCD S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨SCD.base⟩
  | @insert x S hx ih =>
    obtain ⟨D⟩ := ih
    exact ⟨D.add hx⟩

#print axioms SCD.rank_unique
#print axioms SCD.adjacent
#print axioms scd_exists

end Dasef.Chains
