import RegionTail

/-! One-sided tails for the block imbalance under a fixed corner word law.
The union is over the entire block pool before inspecting markers. -/
noncomputable section
namespace Dasef.Corner
open Finset Real Conditional MarkerHash MarkerRate
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

def meanCount (s n : ℕ) (m : C → ℕ) (a : Finset C) : ℝ :=
  (s : ℝ) * (∑ x ∈ a, m x : ℕ) / n

def test (S : Finset (Fin n)) (m : C → ℕ) (a : Finset C) (δ : ℝ)
    (w : Row n m) :=
  exceeds S ⌊meanCount S.card n m a + δ*S.card⌋₊ (sites a w.1)

theorem test_sum (S : Finset (Fin n)) (m : C → ℕ) (a : Finset C) {δ : ℝ}
    (hn : 0 < n) (hm : ∑ x, m x = n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hbig : 8 ≤ δ*S.card) (ht : order S.card δ ≤ ∑ x ∈ a, m x) :
    (∑ w, test S m a δ w) ≤
      Fintype.card (Row n m) * exp (-(δ^2 * S.card / 56)) := by
  have hr : ∑ x ∈ a, m x ≤ n := by
    rw [← hm]
    exact sum_le_sum_of_subset (subset_univ _)
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have ht' : 2 * order S.card δ ≤ n := by
    have ho : (order S.card δ : ℝ) ≤ δ*S.card / 4 := Nat.floor_le (by positivity)
    have hs' : (S.card : ℝ) ≤ n := by exact_mod_cast hs
    have h : 2*(order S.card δ : ℝ) ≤ n := by
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) S.card) hd']
    exact_mod_cast h
  exact region_tail m a S hn hr rfl hd hd' hbig ht ht'
    (le_of_lt (Nat.lt_floor_add_one _))

def countAt (S : Finset (Fin n)) (a : Finset C) (w : Fin n → C) : ℝ :=
  (S ∩ sites a w).card

def gap (S : Finset (Fin n)) (x y : C) (w : Fin n → C) : ℝ :=
  countAt S {y} w - countAt S {x} w

theorem complement (S : Finset (Fin n)) (x : C) (w : Fin n → C) :
    countAt S {x}ᶜ w + countAt S {x} w = S.card := by
  have eq : S ∩ sites {x}ᶜ w = S \ (S ∩ sites {x} w) := by
    ext i
    simp [sites]
  unfold countAt
  rw [eq, ← Nat.cast_add, card_sdiff_add_card_eq_card (inter_subset_left : S ∩ _ ⊆ S)]

theorem gap_bound (S : Finset (Fin n)) (m : C → ℕ) (x y : C) {δ D : ℝ}
    (hd : 0 < δ)
    (hb : meanCount S.card n m {y} + meanCount S.card n m {x}ᶜ -
      S.card + 2*δ*S.card ≤ D) (w : Row n m) :
    (if D < gap S x y w.1 then (1:ℝ) else 0) ≤ test S m {y} δ w + test S m {x}ᶜ δ w := by
  have h (a : Finset C) : test S m a δ w = 1 ∨
      (test S m a δ w = 0 ∧ countAt S a w ≤ meanCount S.card n m a + δ*S.card) := by
    unfold test exceeds
    split
    · exact Or.inl rfl
    next h =>
      right
      refine ⟨rfl, le_trans ?_ (Nat.floor_le (show 0 ≤ meanCount S.card n m a + δ*S.card
        by unfold meanCount; positivity))⟩
      unfold countAt
      exact_mod_cast (le_of_lt (not_le.mp h))
  have hc := complement S x w.1
  unfold gap
  split <;> rcases h {y} with hy|⟨hy,hy'⟩ <;>
    rcases h {x}ᶜ with hx|⟨hx,hx'⟩ <;> linarith

variable {J : Type} [Fintype J]
open scoped Classical in
theorem pool_bound (S : J → Finset (Fin n)) (m : C → ℕ) (x y : J → C)
    {δ D : ℝ} {s : ℕ} (hs : ∀ j, (S j).card = s)
    (hn : 0 < n) (hm : ∑ c, m c = n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hbig : 8 ≤ δ*s)
    (ht : ∀ j, order s δ ≤ ∑ c ∈ ({y j} : Finset C), m c)
    (ht' : ∀ j, order s δ ≤ ∑ c ∈ ({x j}ᶜ : Finset C), m c)
    (hb : ∀ j, meanCount s n m {y j} + meanCount s n m {x j}ᶜ - s + 2*δ*s ≤ D) :
    (∑ w : Row n m, if ∃ j, D < gap (S j) (x j) (y j) w.1 then (1:ℝ) else 0) ≤
    Fintype.card (Row n m) * (2 * Fintype.card J * exp (-(δ^2*s/56))) := by
  let F (j : J) (w : Row n m) := test (S j) m {y j} δ w + test (S j) m {x j}ᶜ δ w
  have hp (j : J) (w : Row n m) : 0 ≤ F j w := by
    unfold F test exceeds
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ w : Row n m, ∑ j, F j w := by
      refine sum_le_sum fun w _ => ?_
      split
      next h =>
        obtain ⟨j,hj⟩ := h
        have hg := gap_bound (S j) m (x j) (y j) hd (D := D) (by rw [hs]; exact hb j) w
        rw [ite_eq_left hj] at hg
        exact hg.trans (single_le_sum (fun j _ => hp j w) (mem_univ j))
      next => exact sum_nonneg fun j _ => hp j w
    _ ≤ ∑ _ : J, (2:ℝ) * (Fintype.card (Row n m) * exp (-(δ^2*s/56))) := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      unfold F
      rw [sum_add_distrib, two_mul]
      rw [← hs j] at hbig ⊢
      exact add_le_add (test_sum _ _ _ hn hm hd hd' hbig (by rw [hs]; exact ht j))
        (test_sum _ _ _ hn hm hd hd' hbig (by rw [hs]; exact ht' j))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

#print axioms test_sum
#print axioms complement
#print axioms gap_bound
#print axioms pool_bound
end Dasef.Corner
