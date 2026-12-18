import Designation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One-sided averaging. Marker counts and the size of the initial layer may
depend on every single seed, without independence from the endpoint laws. -/
namespace Dasef.Average
noncomputable section
open Finset Dasef.Designation
variable {Z I S A : Type} [Fintype Z] [Fintype I] [Fintype S] [Fintype A]
  [DecidableEq Z] [DecidableEq I]

theorem desc_bound (a b u : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j < u, ρ * ((b - j : ℕ) : ℝ) ≤ ((a - j : ℕ) : ℝ)) :
    ρ ^ u * (b.descFactorial u : ℝ) ≤ a.descFactorial u := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have hb := ih (fun j hj => h j (by omega))
    calc
      _ = (ρ * ((b - u : ℕ) : ℝ)) * (ρ ^ u * (b.descFactorial u : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (h u (by omega)) hb (by positivity) (by positivity)

theorem marker_bound (m : Marker) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j < m.u, ρ * ((m.b + m.u - j : ℕ) : ℝ) ≤ ((m.a - j : ℕ) : ℝ)) :
    ρ ^ m.u ≤ m.ratio := by
  have hb := desc_bound m.a (m.b + m.u) m.u hρ h
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hb
  have hpos : (0 : ℝ) < m.u.factorial := by exact_mod_cast Nat.factorial_pos _
  have hd : (0 : ℝ) < (m.b + m.u).choose m.u := by
    exact_mod_cast Nat.choose_pos (show m.u ≤ m.b + m.u by omega)
  rw [Marker.ratio, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hpos
  rwa [mul_left_comm (m.u.factorial : ℝ)]

def weight (w : I → S → ℝ) (s : I → S) : ℝ := ∏ i, w i (s i)

def blockAt (b : I → S → Block) (s : I → S) (i : I) := b i (s i)

def admissible (m : Z → Marker) (b : I → Block) (L : Layer Z I) : Prop :=
  (∀ z, (m z).u ≤ (m z).a) ∧ (∀ z, (m z).v ≤ (m z).b) ∧
    L.allowed (fun z => (m z).a - (m z).u) (fun i => (b i).k)

theorem single (m : Z → Marker) (b : I → Block) (L : Layer Z I)
    (ha : admissible m b L)
    {ρ N : ℝ} (hρ : 0 ≤ ρ)
    (hN : (initialCount m b L : ℝ) ≤ N)
    (h : ∀ z, ∀ j < (m z).u, ρ * (((m z).b + (m z).u - j : ℕ) : ℝ) ≤
      (((m z).a - j : ℕ) : ℝ)) :
    (1 / N) * ρ ^ (∑ z, (m z).u) * (∏ i, (b i).starts * (b i).factor)
      ≤ probability m b L := by
  have ip : (0 : ℝ) < initialCount m b L := by
    exact_mod_cast initialCount_pos m b L ha.2.2
  rw [exact_designation m b L ha.1 ha.2.1 ha.2.2, prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    mul_assoc ((1 / (initialCount m b L : ℝ)) * _)]
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul (one_div_le_one_div_of_le ip hN)
      (prod_le_prod₀ (fun z _ => pow_nonneg hρ _) (fun z _ => marker_bound (m z) hρ (h z)))
      (prod_nonneg fun z _ => pow_nonneg hρ _) (by positivity)
  · exact mul_nonneg (prod_nonneg fun i _ => (b i).starts_nonneg)
        (prod_nonneg fun i _ => (b i).factor_nonneg)

theorem seed_bound (m : (I → S) → Z → Marker) (b : I → S → Block)
    (L : (I → S) → Layer Z I) (w : I → S → ℝ) (hw : ∀ i s, 0 ≤ w i s)
    {ρ N : ℝ} (hρ : 0 ≤ ρ) (hN0 : 0 < N) (steps : ℕ)
    (ha : ∀ s, admissible (m s) (blockAt b s) (L s))
    (hN : ∀ s, (initialCount (m s) (blockAt b s) (L s) : ℝ) ≤ N)
    (hs : ∀ s, (∑ z, (m s z).u) = steps)
    (h : ∀ s z, ∀ j < (m s z).u, ρ * (((m s z).b + (m s z).u - j : ℕ) : ℝ) ≤
      (((m s z).a - j : ℕ) : ℝ))
    (g : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (he : ∀ i, g i ≤ ∑ x, w i x * ((b i x).starts * (b i x).factor)) :
    1 / N * ρ ^ steps * (∏ i, g i) ≤
      ∑ s, weight w s * probability (m s) (blockAt b s) (L s) := by
  classical
  apply le_trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (s := univ) (fun i _ => hg i) (fun i _ => he i)) (by positivity))
  rw [Fintype.prod_sum, mul_sum]
  refine sum_le_sum ?_
  intro s _
  have hsingle := single (m s) (blockAt b s) (L s) (ha s) hρ (hN s) (h s)
  rw [hs] at hsingle
  rw [prod_mul_distrib, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsingle (prod_nonneg fun i _ => hw i _)

/-- Carry a pointwise seed estimate through any nonnegative packing law.
In particular the packing need not factor across the different cuts. -/
theorem schedule_bound (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (P R : A → ℝ)
    (window marker initial Λ : ℝ) (hw : 0 ≤ window)
    (h : ∀ a, initial * marker * (Λ * R a) ≤ P a) :
    window * initial * marker * Λ * (∑ a, p a * R a) ≤
      window * ∑ a, p a * P a := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro a _
  calc
    _ = window * (p a * (initial * marker * (Λ * R a))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h a) (hp a)) hw

#print axioms desc_bound
#print axioms marker_bound
#print axioms single
#print axioms seed_bound
#print axioms schedule_bound
end
end Dasef.Average
