import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Conditioning the slot injection on all current group IDs

Y indexes prescribed slots, X indexes remaining slots, and B is the entire
group set. Any prescribed embedding p is allowed. The unassigned groups are
the complement of its range, without relabeling the groups. In the schedule
application the present slots are fixed only after synchronization.
-/

noncomputable section
namespace Dasef.Pinned
open Finset

variable {X Y B : Type} (p : Y ↪ B)

abbrev Free := ↥(Set.range p)ᶜ

abbrev Fixed (X : Type) := {a : Y ⊕ X ↪ B // ∀ y, a (.inl y) = p y}

/-- Extend any injection into the unused groups by the prescribed values. -/
def extend (a : X ↪ Free p) : Y ⊕ X ↪ B :=
  Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted.symm ⟨p, a⟩

@[simp] theorem extend_left (a : X ↪ Free p) (y : Y) : extend p a (.inl y) = p y := rfl

@[simp] theorem extend_right (a : X ↪ Free p) (x : X) :
    extend p a (.inr x) = (a x : B) := rfl

/-- The remaining values of an extension avoid every pinned group by injectivity. -/
def restrict (a : Fixed p X) : X ↪ Free p where
  toFun x := ⟨a.val (.inr x), by
    rintro ⟨y,hy⟩
    have eq : (Sum.inl y : Y ⊕ X) = .inr x := a.val.injective ((a.property y).trans hy)
    cases eq⟩
  inj' := fun _ _ h => Sum.inr.inj (a.val.injective (congrArg Subtype.val h))

def completions (X : Type) : Fixed p X ≃ (X ↪ Free p) where
  toFun := restrict p
  invFun a := ⟨extend p a, extend_left p a⟩
  left_inv a := by
    apply Subtype.ext
    ext s
    cases s with
    | inl y => exact (a.property y).symm
    | inr x => rfl
  right_inv _ := rfl

variable [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]

def event (X : Type) [Fintype X] :=
  univ.filter (fun a : Y ⊕ X ↪ B => ∀ y, a (.inl y) = p y)

theorem free_card : Fintype.card (Free p) = Fintype.card B - Fintype.card Y := by
  exact (Fintype.card_compl_set (Set.range p)).trans
    (congrArg (fun n => Fintype.card B - n) (Fintype.card_range p))

theorem fixed_card (X : Type) [Fintype X] :
    (event p X).card = Fintype.card (X ↪ Free p) := by
  rw [← Fintype.card_congr (completions p X)]
  exact (Fintype.card_subtype _).symm

theorem event_card (X : Type) [Fintype X] :
    (event p X).card = (Fintype.card B - Fintype.card Y).descFactorial (Fintype.card X) := by
  rw [fixed_card, Fintype.card_embedding_eq, free_card]

theorem event_pos (h : Fintype.card Y + Fintype.card X ≤ Fintype.card B) :
    0 < (event p X).card := by
  rw [event_card, Nat.descFactorial_pos]
  omega

/-- The conditioned random injection, read on the unpinned slots, has exactly
the uniform law on all injections into the unused groups. -/
theorem conditional_average (F : (X ↪ Free p) → ℝ) :
    (∑ a : Fixed p X, F (restrict p a)) / Fintype.card (Fixed p X) =
      (∑ b, F b) / Fintype.card (X ↪ Free p) := by
  rw [Fintype.card_congr (completions p X)]
  exact congrArg (fun v : ℝ => v / Fintype.card (X ↪ Free p)) ((completions p X).sum_comp F)

theorem event_sum (F : (Y ⊕ X ↪ B) → ℝ) :
    (∑ a ∈ event p X, F a) = ∑ b : X ↪ Free p, F (extend p b) := by
  refine sum_bij' (fun a ha => restrict p ⟨a, (mem_filter.mp ha).2⟩)
    (fun b _ => extend p b) (fun _ _ => mem_univ _)
    (fun b _ => mem_filter.mpr ⟨mem_univ _, extend_left p b⟩) ?_ ?_ ?_
  · intro a ha
    exact congrArg Subtype.val ((completions p X).symm_apply_apply ⟨a,(mem_filter.mp ha).2⟩)
  · intros; rfl
  · intro a ha
    exact congrArg F (congrArg Subtype.val
      ((completions p X).symm_apply_apply ⟨a,(mem_filter.mp ha).2⟩)).symm

theorem event_average (F : (Y ⊕ X ↪ B) → ℝ) :
    (∑ a ∈ event p X, F a) / (event p X).card =
      (∑ b : X ↪ Free p, F (extend p b)) / Fintype.card (X ↪ Free p) := by
  rw [event_sum, fixed_card]

theorem full_card (X : Type) [Fintype X] :
    Fintype.card (Y ⊕ X ↪ B) =
      (event p X).card * (Fintype.card B).descFactorial (Fintype.card Y) := by
  rw [event_card, Fintype.card_embedding_eq, Fintype.card_sum]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n := Fintype.card B)
      (Nat.le_add_right (Fintype.card Y) (Fintype.card X))).symm

/-- With enough groups, prescribing all of the current IDs costs exactly one
over the falling factorial, independently of the number of remaining slots. -/
theorem probability (h : Fintype.card Y + Fintype.card X ≤ Fintype.card B) :
    ((event p X).card : ℝ) / Fintype.card (Y ⊕ X ↪ B) =
      1 / ((Fintype.card B).descFactorial (Fintype.card Y) : ℝ) := by
  have hp : ((event p X).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (event_pos p h).ne'
  rw [full_card p X, Nat.cast_mul, ← div_div, div_self hp]

/-- Unconditional contribution of the event equals the schedule probability
times the mean of the remaining injections. -/
theorem masked_average (F : (Y ⊕ X ↪ B) → ℝ) :
    (∑ a ∈ event p X, F a) / Fintype.card (Y ⊕ X ↪ B) =
      (1 / ((Fintype.card B).descFactorial (Fintype.card Y) : ℝ)) *
        ((∑ b : X ↪ Free p, F (extend p b)) / Fintype.card (X ↪ Free p)) := by
  rw [full_card p X, Nat.cast_mul, ← div_div, event_average, mul_comm, mul_one_div]

#print axioms extend_left
#print axioms extend_right
#print axioms free_card
#print axioms fixed_card
#print axioms event_card
#print axioms event_pos
#print axioms conditional_average
#print axioms event_sum
#print axioms event_average
#print axioms full_card
#print axioms probability
#print axioms masked_average

end Dasef.Pinned
