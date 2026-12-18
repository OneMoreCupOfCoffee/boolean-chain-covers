import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite exposure trees

A law at an internal node is a mixture of child laws. Children may share
outcomes. At each node only their conditional means need to be close.
-/

noncomputable section
namespace Dasef.Reveal

open Finset Real

variable {α β : Type*}

/-- Weighted mean on a fixed finite set of outcomes. -/
def mean (Ω : Finset α) (p U : α → ℝ) : ℝ := ∑ x ∈ Ω, p x * U x

/-- A depth-`n` weighted tree revealing the payoff `U`, with conditional
means at sibling nodes differing by at most `c`. -/
inductive Tree (Ω : Finset α) (U : α → ℝ) (c : ℝ) : ℕ → (α → ℝ) → Prop where
  | leaf {p : α → ℝ} (hp : ∀ x ∈ Ω, 0 ≤ p x) (h1 : ∑ x ∈ Ω, p x = 1)
      (hu : ∀ x ∈ Ω, 0 < p x → U x = mean Ω p U) : Tree Ω U c 0 p
  | branch {β : Type*} {n : ℕ} {p : α → ℝ} (s : Finset β)
      (q : β → ℝ) (w : β → α → ℝ)
      (hq : ∀ i ∈ s, 0 ≤ q i) (h1 : ∑ i ∈ s, q i = 1)
      (law : ∀ x ∈ Ω, p x = ∑ i ∈ s, q i * w i x)
      (spread : ∀ i ∈ s, ∀ j ∈ s, |mean Ω (w i) U - mean Ω (w j) U| ≤ c)
      (sub : ∀ i ∈ s, Tree Ω U c n (w i)) : Tree Ω U c (n + 1) p

variable {Ω : Finset α} {p U : α → ℝ} {n : ℕ} {c : ℝ}

/-- Expectations commute with the mixture at each node. -/
theorem mean_mix {s : Finset β} {q : β → ℝ} {w : β → α → ℝ}
    (law : ∀ x ∈ Ω, p x = ∑ i ∈ s, q i * w i x) (f : α → ℝ) :
    mean Ω p f = mean s q (fun i => mean Ω (w i) f) := by
  unfold mean
  calc
    _ = ∑ x ∈ Ω, ∑ i ∈ s, q i * (w i x * f x) := by
      refine sum_congr rfl fun x hx => ?_
      rw [law x hx, sum_mul]
      simp only [mul_assoc]
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

private theorem two_points (x y t : ℝ) (hd : |x - y| ≤ c) :
    exp (t * (x - y)) + exp (t * (y - x)) ≤ 2 * exp ((t * c) ^ 2 / 2) := by
  have hs : (x - y) ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have h : Real.cosh (t * (x - y)) ≤ exp ((t * c) ^ 2 / 2) := by
    apply (Real.cosh_le_exp_half_sq _).trans
    rw [exp_le_exp, mul_pow, mul_pow]
    gcongr
  rw [Real.cosh_eq, ← mul_neg, neg_sub] at h
  linarith

/-- Symmetrize against a second draw from the same node. Jensen's inequality
and the hyperbolic cosine bound give a centered exponential moment. -/
theorem centered_step (s : Finset β) (q m : β → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (h1 : ∑ i ∈ s, q i = 1)
    (hd : ∀ i ∈ s, ∀ j ∈ s, |m i - m j| ≤ c) (t : ℝ) :
    (∑ i ∈ s, q i * exp (t * (m i - mean s q m))) ≤ exp ((t * c) ^ 2 / 2) := by
  let F (i j : β) := q i * q j * exp (t * (m i - m j))
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, F i j := by
      refine sum_le_sum fun i hi => ?_
      have hj := convexOn_exp.map_sum_le (p := fun j => t * (m i - m j))
        hq h1 (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hj
      have he : (∑ j ∈ s, q j * (t * (m i - m j))) = t * (m i - mean s q m) := by
        simp_rw [mul_left_comm _ t, ← mul_sum, mul_sub (q _), sum_sub_distrib,
          ← sum_mul, h1, one_mul, mean]
      rw [he] at hj
      simpa only [F, mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hj (hq i hi)
    _ ≤ _ := by
      have h : (∑ i ∈ s, ∑ j ∈ s, (F i j + F j i)) ≤ 2 * exp ((t * c) ^ 2 / 2) := by
        calc
          _ ≤ ∑ i ∈ s, ∑ j ∈ s, q i * q j * (2 * exp ((t * c) ^ 2 / 2)) := by
            refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
            dsimp [F]
            rw [mul_comm (q j) (q i), ← mul_add]
            exact mul_le_mul_of_nonneg_left (two_points _ _ _ (hd i hi j hj))
              (mul_nonneg (hq i hi) (hq j hj))
          _ = _ := by simp_rw [← sum_mul, ← mul_sum, h1, mul_one, h1, one_mul]
      have swap : (∑ i ∈ s, ∑ j ∈ s, F j i) = ∑ i ∈ s, ∑ j ∈ s, F i j := sum_comm
      simp only [sum_add_distrib, swap] at h
      linarith

/-- One bounded-difference reveal, without any independence assumption. -/
theorem step (s : Finset β) (q m : β → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (h1 : ∑ i ∈ s, q i = 1)
    (hd : ∀ i ∈ s, ∀ j ∈ s, |m i - m j| ≤ c) (t : ℝ) :
    (∑ i ∈ s, q i * exp (t * m i)) ≤ exp (t * mean s q m + (t * c) ^ 2 / 2) := by
  calc
    _ = (∑ i ∈ s, q i * exp (t * (m i - mean s q m))) * exp (t * mean s q m) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← exp_add, mul_sub, sub_add_cancel]
    _ ≤ exp ((t * c) ^ 2 / 2) * exp (t * mean s q m) :=
      mul_le_mul_of_nonneg_right (centered_step s q m hq h1 hd t) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_comm]

/-- Exposing all `n` levels adds at most `n * (t * c)^2 / 2` to the log-MGF. -/
theorem mgf (h : Tree Ω U c n p) (t : ℝ) :
    (∑ x ∈ Ω, p x * exp (t * U x)) ≤
      exp (t * mean Ω p U + (n : ℝ) * ((t * c) ^ 2 / 2)) := by
  induction h with
  | @leaf p hp h1 hu =>
    calc
      _ = ∑ x ∈ Ω, p x * exp (t * mean Ω p U) := by
        refine sum_congr rfl fun x hx => ?_
        rcases (hp x hx).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [hu x hx h]
      _ ≤ _ := by rw [← sum_mul, h1]; simp
  | @branch β n p s q w hq h1 law spread _ ih =>
    let m (i : β) := mean Ω (w i) U
    calc
      _ = ∑ i ∈ s, q i * ∑ x ∈ Ω, w i x * exp (t * U x) :=
        mean_mix law (fun x => exp (t * U x))
      _ ≤ ∑ i ∈ s, q i * exp (t * m i + (n : ℝ) * ((t * c) ^ 2 / 2)) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih i hi) (hq i hi)
      _ = (∑ i ∈ s, q i * exp (t * m i)) * exp ((n : ℝ) * ((t * c) ^ 2 / 2)) := by
        simp only [exp_add, sum_mul, mul_assoc]
      _ ≤ exp (t * mean s q m + (t * c) ^ 2 / 2) * exp ((n : ℝ) * ((t * c) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (step s q m hq h1 spread t) (exp_pos _).le
      _ = _ := by
        rw [← exp_add, mean_mix law U]
        dsimp [m]
        congr 1
        push_cast
        ring

/-- Tests on both signs at scale `r`. The two numerical hypotheses control
the bias and the sum of squared conditional spreads in units of that scale. -/
theorem tests (h : Tree Ω U c n p) {r A B : ℝ} (hr : 0 < r)
    (ha : |mean Ω p U| ≤ A * r) (hv : (n : ℝ) * c ^ 2 ≤ B * r ^ 2) (k : ℕ) :
    (∑ x ∈ Ω, p x * (exp (k * (U x / r)) + exp (k * (-U x / r)))) ≤
      2 * exp (k * A + (k : ℝ) ^ 2 * B / 2) := by
  have hs (t : ℝ) (ht : |t| = k / r) :
      (∑ x ∈ Ω, p x * exp (t * U x)) ≤ exp (k * A + (k : ℝ) ^ 2 * B / 2) := by
    apply (mgf h t).trans
    rw [exp_le_exp]
    apply add_le_add
    · calc
        t * mean Ω p U ≤ |t * mean Ω p U| := le_abs_self _
        _ ≤ (k : ℝ) / r * (A * r) := by
          rw [abs_mul, ht]
          exact mul_le_mul_of_nonneg_left ha (by positivity)
        _ = _ := by field_simp
    · calc
        (n : ℝ) * ((t * c) ^ 2 / 2) = |t| ^ 2 * ((n : ℝ) * c ^ 2) / 2 := by
          rw [sq_abs]
          ring
        _ ≤ |t| ^ 2 * (B * r ^ 2) / 2 := by gcongr
        _ = _ := by rw [ht]; field_simp
  have pos (y : ℝ) : (k : ℝ) * (y / r) = k / r * y := by ring
  have neg (y : ℝ) : (k : ℝ) * (-y / r) = -(k / r) * y := by ring
  simp only [neg, pos, mul_add, sum_add_distrib, two_mul]
  exact add_le_add (hs _ (abs_of_nonneg (by positivity)))
    (hs _ (by rw [abs_neg, abs_of_nonneg (by positivity)]))

#print axioms mean_mix
#print axioms centered_step
#print axioms step
#print axioms mgf
#print axioms tests

end Dasef.Reveal
