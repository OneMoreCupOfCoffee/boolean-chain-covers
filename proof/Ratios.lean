import Layers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact normalization of the earlier-move binomial factors

A move here goes from the observed table back to the earlier layer. Its
source count decreases. The normalizing multinomial uses the actual
post-move margins, which may differ from the lower-corner margins.
-/

noncomputable section

namespace Dasef.Ratios

open Finset Layers

variable {C B : Type}

/-- None keeps a row fixed. A triple gives the source, destination and
number of occurrences to transfer in that row. -/
def Fits (x y : C → ℕ) : Option (C × C × ℕ) → Prop
  | none => y = x
  | some (i, j, w) =>
    i ≠ j ∧ w ≤ x i ∧ y i = x i - w ∧ y j = x j + w ∧
      ∀ k, k ≠ i → k ≠ j → y k = x k

/-- The binomial likelihood factor. Negative shifted lower indices give
zero, including in cases where natural subtraction would truncate to zero. -/
def factor (x : C → ℕ) : Option (C × C × ℕ) → ℝ
  | none => 1
  | some (i, j, w) =>
    if w ≤ x i then ((x i + x j).choose (x i - w) : ℝ) / (x i + x j).choose (x i)
    else 0

variable [Fintype C]

private theorem multi_ne (x : C → ℕ) : (Nat.multinomial univ x : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'

private theorem pair_product [DecidableEq C] (x : C → ℕ) (i j : C) (hij : i ≠ j) :
    (∏ k, (x k).factorial) * (x i + x j).choose (x i) =
      (x i + x j).factorial * ∏ k ∈ (univ.erase i).erase j, (x k).factorial := by
  have hj : j ∈ (univ : Finset C).erase i := by simp [hij.symm]
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (x i) (x j))
  rw [Nat.add_sub_cancel_left] at hc
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, ← hc]
  ring

private theorem transfer_ratio (x y : C → ℕ) (i j : C) (hij : i ≠ j)
    (hs : y i + y j = x i + x j) (hrest : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    (Nat.multinomial univ y : ℝ) / Nat.multinomial univ x =
      ((x i + x j).choose (y i) : ℝ) / (x i + x j).choose (x i) := by
  classical
  let r := ((univ : Finset C).erase i).erase j
  have hr (k : C) (hk : k ∈ r) : y k = x k := by
    simp only [r, mem_erase] at hk
    exact hrest k hk.2.1 hk.1
  have hsum : ∑ k, y k = ∑ k, x k := by
    have hj : j ∈ (univ : Finset C).erase i := by simp [hij.symm]
    have he : ∑ k ∈ r, y k = ∑ k ∈ r, x k := sum_congr rfl hr
    rw [← add_sum_erase _ y (mem_univ i), ← add_sum_erase _ y hj,
      ← add_sum_erase _ x (mem_univ i), ← add_sum_erase _ x hj,
      ← add_assoc, ← add_assoc, hs, he]
  have hm : (∏ k, (y k).factorial) * Nat.multinomial univ y =
      (∏ k, (x k).factorial) * Nat.multinomial univ x := by
    rw [Nat.multinomial_spec, Nat.multinomial_spec, hsum]
  have hc : (∏ k, (y k).factorial) * (x i + x j).choose (y i) =
      (∏ k, (x k).factorial) * (x i + x j).choose (x i) := by
    have h := pair_product y i j hij
    rw [hs] at h
    rw [h, pair_product x i j hij]
    exact congrArg ((x i + x j).factorial * ·)
      (prod_congr rfl fun k hk => congrArg Nat.factorial (hr k hk))
  have hn : ((x i + x j).choose (x i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [div_eq_div_iff (multi_ne x) hn]
  norm_cast
  apply Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos univ y)
  rw [← mul_assoc, hm, mul_right_comm, ← hc, mul_assoc]

/-- A single reverse transfer in a feasible row leaves only a binomial ratio. -/
theorem row_ratio (x y : C → ℕ) (op : Option (C × C × ℕ)) (h : Fits x y op) :
    (Nat.multinomial univ y : ℝ) / Nat.multinomial univ x = factor x op := by
  rcases op with _ | ⟨i, j, w⟩
  · change y = x at h
    rw [h, div_self (multi_ne x)]
    rfl
  · obtain ⟨hij, hle, hi, hj, ho⟩ := h
    rw [transfer_ratio x y i j hij (by omega) ho, hi, factor, ite_eq_left hle]

variable [Fintype B]

/-- Exact sign and placement of both full-layer normalizers. -/
theorem weight_ratio (m m' : C → ℕ) (T T' : B → C → ℕ) (op : B → Option (C × C × ℕ))
    (h : ∀ b, Fits (T b) (T' b) (op b)) :
    weight m' T' / weight m T =
      (Nat.multinomial univ m : ℝ) / Nat.multinomial univ m' * ∏ b, factor (T b) (op b) := by
  have hr (b : B) := row_ratio _ _ _ (h b)
  simp_rw [← hr]
  rw [weight, weight, prod_div_distrib, div_div_eq_mul_div]
  ring

/-- A common shifted margin allows the normalizer to come outside the
assignment average. This works for any real weights. -/
theorem averaged_ratio {S : Type*} [Fintype S] (p : S → ℝ)
    (m m' : C → ℕ) (T : B → C → ℕ) (T' : S → B → C → ℕ)
    (op : S → B → Option (C × C × ℕ))
    (h : ∀ s b, Fits (T b) (T' s b) (op s b)) :
    (∑ s, p s * (weight m' (T' s) / weight m T)) =
      (Nat.multinomial univ m : ℝ) / Nat.multinomial univ m' *
        ∑ s, p s * ∏ b, factor (T b) (op s b) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [weight_ratio _ _ _ _ _ (h s), mul_left_comm]

/-- Translate the closed lower-tail threshold to the binomial products.
The shifted layer size occurs in the numerator of the product threshold. -/
theorem threshold_iff {S : Type*} [Fintype S] (p : S → ℝ)
    (m m' : C → ℕ) (T : B → C → ℕ) (T' : S → B → C → ℕ)
    (op : S → B → Option (C × C × ℕ))
    (h : ∀ s b, Fits (T b) (T' s b) (op s b)) (c : ℝ) :
    (∑ s, p s * (weight m' (T' s) / weight m T)) ≤ c ↔
      (∑ s, p s * ∏ b, factor (T b) (op s b)) ≤
        c * Nat.multinomial univ m' / Nat.multinomial univ m := by
  have hm : (0 : ℝ) < Nat.multinomial univ m := by exact_mod_cast Nat.multinomial_pos _ _
  have hm' : (0 : ℝ) < Nat.multinomial univ m' := by exact_mod_cast Nat.multinomial_pos _ _
  rw [averaged_ratio _ _ _ _ _ _ h, div_mul_eq_mul_div, div_le_iff₀ hm', le_div_iff₀ hm,
    mul_comm (Nat.multinomial univ m : ℝ)]

private theorem total (size : B → ℕ) (m : C → ℕ) (T : B → C → ℕ)
    (hT : Feasible size m T) : ∑ c, m c = ∑ b, size b := by
  simp_rw [← hT.2, ← hT.1]
  exact sum_comm

/-- The corresponding ratio of probabilities under the two uniform word
laws, with the row lengths held fixed. -/
theorem probability_ratio [DecidableEq B] [DecidableEq C] (size : B → ℕ)
    (m m' : C → ℕ) (T T' : B → C → ℕ) (op : B → Option (C × C × ℕ))
    (hT : Feasible size m T) (hT' : Feasible size m' T')
    (h : ∀ b, Fits (T b) (T' b) (op b)) :
    probability size m' T' / probability size m T =
      (Nat.multinomial univ m : ℝ) / Nat.multinomial univ m' * ∏ b, factor (T b) (op b) := by
  rw [table_probability size m' T' (total _ _ _ hT') hT',
      table_probability size m T (total _ _ _ hT) hT]
  exact weight_ratio m m' T T' op h

/-- The multiplier for one additional margin transfer is the old source
count divided by one plus the old destination count. -/
theorem unit_ratio (x y : C → ℕ) (i j : C) (h : Fits x y (some (i, j, 1))) :
    (Nat.multinomial univ y : ℝ) / Nat.multinomial univ x =
      (x i : ℝ) / ((x j : ℝ) + 1) := by
  have hx : 1 ≤ x i := h.2.1
  have hn : ((x i + x j).choose (x i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [row_ratio x y _ h, factor, ite_eq_left hx, div_eq_div_iff hn (by positivity)]
  norm_cast
  have he := Nat.choose_succ_right_eq (x i + x j) (x i - 1)
  rw [show x i - 1 + 1 = x i by omega, show x i + x j - (x i - 1) = x j + 1 by omega] at he
  rw [← he, mul_comm]

/-- Explicit bounds after a sequence of marker corrections. The reference
window applies to the source and destination at every step. -/
theorem marker_bounds (x : ℕ → C → ℕ) (n : ℕ) {l u : ℝ}
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hstep : ∀ k < n, ∃ i j, Fits (x k) (x (k+1)) (some (i, j, 1)))
    (hwin : ∀ k < n, ∀ c, l ≤ (x k c : ℝ) ∧ (x k c : ℝ) ≤ u) :
    (l / (u + 1)) ^ n ≤ (Nat.multinomial univ (x n) : ℝ) / Nat.multinomial univ (x 0) ∧
    (Nat.multinomial univ (x n) : ℝ) / Nat.multinomial univ (x 0) ≤ (u / (l + 1)) ^ n := by
  induction n with
  | zero =>
    rw [div_self (multi_ne _), pow_zero, pow_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun k hk => hstep k (by omega)) (fun k hk => hwin k (by omega))
    obtain ⟨i, j, h⟩ := hstep n (by omega)
    have hw := hwin n (by omega)
    have he :
        (Nat.multinomial univ (x (n+1)) : ℝ) / Nat.multinomial univ (x 0) =
        (Nat.multinomial univ (x n) : ℝ) / Nat.multinomial univ (x 0) *
        ((x n i : ℝ) / ((x n j : ℝ) + 1)) := by
      rw [← unit_ratio _ _ i j h, mul_comm, div_mul_div_cancel₀ (multi_ne _)]
    have hlo' : l / (u + 1) ≤ (x n i : ℝ) / ((x n j : ℝ) + 1) :=
      div_le_div₀ (Nat.cast_nonneg _) (hw i).1 (by positivity) (add_le_add (hw j).2 le_rfl)
    have hhi' : (x n i : ℝ) / ((x n j : ℝ) + 1) ≤ u / (l + 1) :=
      div_le_div₀ hu (hw i).2 (by positivity) (add_le_add (hw j).1 le_rfl)
    rw [he, pow_succ, pow_succ]
    exact ⟨mul_le_mul hlo hlo' (by positivity) (by positivity),
      mul_le_mul hhi hhi' (by positivity) (by positivity)⟩

#print axioms row_ratio
#print axioms weight_ratio
#print axioms averaged_ratio
#print axioms threshold_iff
#print axioms probability_ratio
#print axioms unit_ratio
#print axioms marker_bounds

end Dasef.Ratios
