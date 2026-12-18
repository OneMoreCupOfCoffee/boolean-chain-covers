import MarkerHash
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential marker error with explicit integer thresholds

Here N is the size of one marker region and k sites are exposed before
the last draw. D is the mean number of remaining sites per residue.
-/

noncomputable section
namespace Dasef.MarkerRate
open Finset Real MarkerHash

/-- The numerator after inflation of the hypergeometric mean.
The residue multiplicity and the sample size are both at most N. -/
theorem numerator {N r s t : ℝ} (hN : 0 < N) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrN : r ≤ N) (hsN : s ≤ N) (ht : 0 ≤ t) (htN : 2 * t ≤ N) :
    s * r / (N + 1 - t) ≤ s * r / N + 2 * t := by
  have hm : 0 ≤ s * r / N := by positivity
  have hu : s * r / N ≤ N :=
    (div_le_iff₀ hN).mpr (mul_le_mul hsN hrN hr hN.le)
  have he : s * r / N * N = s * r := div_mul_cancel₀ _ hN.ne'
  rw [div_le_iff₀ (by linarith : 0 < N + 1 - t)]
  nlinarith [mul_le_mul_of_nonneg_right hu ht, mul_le_mul_of_nonneg_left htN ht]

/-- A gap of δD/4 at the minimal allowed denominator gives a relative
gap of at least δ/(4C+3). -/
theorem base {x y μ C D δ : ℝ} (hC : 0 ≤ C) (hD : 0 < D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hy : 0 < y) (hμ : μ ≤ C * D)
    (hx : x ≤ μ + δ * D / 2) (hlo : μ + 3 * δ * D / 4 ≤ y) :
    x / y ≤ 1 - δ / (4 * C + 3) := by
  have hp : 0 < 4 * C + 3 := by positivity
  have hpos : 0 ≤ 1 - δ / (4 * C + 3) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  rw [div_le_iff₀ hy]
  apply hx.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hlo hpos)
  have hgap : δ / (4 * C + 3) * (μ + 3 * δ * D / 4) ≤ δ * D / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hμ hδ.le,
      mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hδ.le hD.le)]
  rw [sub_mul, one_mul]
  linarith

theorem power {x d : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 - d) (t : ℕ) :
    x ^ t ≤ exp (-(d * t)) := by
  have hle : x ≤ exp (-d) := h.trans (by linarith [Real.add_one_le_exp (-d)])
  rw [show -(d * (t : ℝ)) = (t : ℝ) * -d by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx hle t

def order (D δ : ℝ) : ℕ := ⌊δ * D / 4⌋₊
def upper (D δ : ℝ) : ℕ := ⌊(1 + δ) * D⌋₊ + 1
def used (s : ℕ) (D δ : ℝ) : ℕ := s + 1 - ⌈(1 - δ) * D⌉₊

variable {N k r s h : ℕ} {C D δ : ℝ}

private theorem order_le (hD : 0 < D) (hδ : 0 < δ) :
    (order D δ : ℝ) ≤ δ * D / 4 := Nat.floor_le (by positivity)

/-- For large enough δD, rounding the order down loses at most a factor of two. -/
theorem order_lower (h : 8 ≤ δ * D) : δ * D / 8 ≤ (order D δ : ℝ) := by
  unfold order
  linarith [Nat.lt_floor_add_one (δ * D / 4)]

private theorem order_fits (hD : 0 < D) (hδ : 0 < δ)
    (hgap : (s : ℝ) * r / N + δ * D ≤ (h : ℝ) + 1) : order D δ ≤ h := by
  have hn : (0 : ℝ) ≤ (s : ℝ) * r / N := by positivity
  have he : (order D δ : ℝ) < (h : ℝ) + 1 := by
    linarith [order_le hD hδ, mul_pos hδ hD]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast he)

/-- The actual binomial-coefficient ratio at order floor(δD/4). -/
theorem tail_exp (hN : 0 < N) (hr : r ≤ N) (hs : s ≤ N)
    (hC : 0 ≤ C) (hD : 0 < D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbig : 8 ≤ δ * D)
    (hscale : (s : ℝ) ≤ C * D) (ht : order D δ ≤ r) (ht2 : 2 * order D δ ≤ N)
    (hgap : (s : ℝ) * r / N + δ * D ≤ (h : ℝ) + 1) :
    tail N r s h (order D δ) ≤ exp (-(δ ^ 2 * D / (8 * (4 * C + 3)))) := by
  let t := order D δ
  have hh : t ≤ h := order_fits hD hδ hgap
  have hn : t ≤ N := ht.trans hr
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : (s : ℝ) * r / N ≤ C * D := by
    apply (div_le_iff₀ hN').mpr
    exact mul_le_mul hscale (Nat.cast_le.mpr hr) (Nat.cast_nonneg _) (by positivity)
  have hu := numerator hN' (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    (Nat.cast_le.mpr hr) (Nat.cast_le.mpr hs) (Nat.cast_nonneg t) (by exact_mod_cast ht2)
  have ht' : (t : ℝ) ≤ δ * D / 4 := order_le hD hδ
  have hy : 0 < (h : ℝ) + 1 - t := by linarith [show (t : ℝ) ≤ h by exact_mod_cast hh]
  have hb := base (x := (s : ℝ) * r / (N + 1 - t)) hC hD hδ hδ1 hy hm
    (by linarith) (by linarith)
  have hden : (0 : ℝ) < N + 1 - t := by linarith [show (t : ℝ) ≤ N by exact_mod_cast hn]
  apply (tail_power hr ht hh).trans
  rw [Nat.cast_sub (by omega : t ≤ h + 1), Nat.cast_sub (by omega : t ≤ N + 1)]
  simp only [Nat.cast_add, Nat.cast_one, div_mul_div_comm]
  rw [mul_comm ((h : ℝ) + 1 - t), ← div_div]
  apply (power (by positivity) hb t).trans
  rw [Real.exp_le_exp, neg_le_neg_iff]
  calc
    _ = δ / (4 * C + 3) * (δ * D / 8) := by rw [div_mul_div_comm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (order_lower hbig) (by positivity)

/-- The rounded upper and used thresholds have the required mean gaps
and imply the two last-site bounds, including natural subtraction. -/
theorem thresholds {m : ℕ} (hm : 0 < m) (hk : k < N)
    (hd : D = ((N - k : ℕ) : ℝ) / m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbal : |(s : ℝ) - (N : ℝ) / m| ≤ 1) :
    (s : ℝ) * ↑(N - k : ℕ) / N + δ * D ≤ (upper D δ : ℝ) + 1 ∧
    (s : ℝ) * k / N + δ * D ≤ (used s D δ : ℝ) + 1 ∧
    (1 - δ) / (m : ℝ) ≤ (↑(s + 1 - used s D δ : ℕ) : ℝ) / ↑(N - k : ℕ) ∧
    (↑(upper D δ - 1 : ℕ) : ℝ) / ↑(N - k : ℕ) ≤ (1 + δ) / (m : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrem : (0 : ℝ) < ↑(N - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 < D := hd.symm ▸ div_pos hrem hm'
  have hremN : (↑(N - k : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hclose : |(s : ℝ) * ↑(N - k : ℕ) / N - D| ≤ 1 := by
    have he : (s : ℝ) * ↑(N - k : ℕ) / N - D =
        (s - (N : ℝ) / m) * (↑(N - k : ℕ) / (N : ℝ)) := by
      rw [hd]
      field_simp
    rw [he, abs_mul, abs_of_nonneg (div_pos hrem hN).le]
    exact (mul_le_of_le_one_left (div_pos hrem hN).le hbal).trans ((div_le_one hN).mpr hremN)
  have heq : (s : ℝ) * k / N + (s : ℝ) * ↑(N - k : ℕ) / N = s := by
    rw [Nat.cast_sub hk.le]
    field_simp
    ring
  have hl : 0 ≤ (1 - δ) * D := mul_nonneg (sub_nonneg.mpr hδ1) hD.le
  have hceil : ⌈(1 - δ) * D⌉₊ ≤ s + 1 := by
    rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    have hD' : D ≤ (N : ℝ) / m := hd.trans_le (div_le_div_of_nonneg_right hremN hm'.le)
    linarith [(abs_le.mp hbal).1, mul_pos hδ hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upper, Nat.cast_add, Nat.cast_one]
    linarith [(abs_le.mp hclose).2, Nat.lt_floor_add_one ((1 + δ) * D)]
  · rw [used, Nat.cast_sub hceil, Nat.cast_add, Nat.cast_one]
    linarith [(abs_le.mp hclose).1, Nat.ceil_lt_add_one hl]
  · rw [le_div_iff₀ hrem, div_mul_eq_mul_div, mul_div_assoc, ← hd,
      used, Nat.sub_sub_self hceil]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ hrem, div_mul_eq_mul_div, mul_div_assoc, ← hd,
      upper, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)

/-- Explicit single-atom error for the sum of residues of a uniform
(k+1)-subset, with moment order and integer thresholds chosen internally. -/
theorem hash_rate {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (ρ : Fin N → A) (a : A) (hk : k < N)
    (hd : D = ((N - k : ℕ) : ℝ) / Fintype.card A)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbig : 8 ≤ δ * D)
    (ht : order D δ ≤ k)
    (hbal : ∀ b, |((positions ρ b).card : ℝ) - (N : ℝ) / Fintype.card A| ≤ 1)
    (hscale : ∀ b, ((positions ρ b).card : ℝ) ≤ C * D) :
    let ε := 2 * (Fintype.card A : ℝ) * exp (-(δ ^ 2 * D / (8 * (4 * C + 3))))
    (1 - δ) / (Fintype.card A : ℝ) - ε ≤ probability ρ (k + 1) a ∧
      probability ρ (k + 1) a ≤ (1 + δ) / (Fintype.card A : ℝ) + ε := by
  intro ε
  have hm : 0 < Fintype.card A := Fintype.card_pos
  have hr : (0 : ℝ) < ↑(N - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 < D := by rw [hd]; positivity
  have ht' : order D δ ≤ N - k := by
    have hD' : D ≤ ((N - k : ℕ) : ℝ) :=
      hd.trans_le (div_le_self hr.le (Nat.one_le_cast.mpr hm))
    have he : (order D δ : ℝ) ≤ ↑(N - k : ℕ) := by
      linarith [order_le hD hδ, mul_le_of_le_one_left hD.le hδ1]
    exact_mod_cast he
  have ht2 : 2 * order D δ ≤ N := by omega
  have th (b : A) := thresholds hm hk hd hδ hδ1 (hbal b)
  let U (_ : A) := upper D δ
  let V (b : A) := used (positions ρ b).card D δ
  have hc (b : A) : order D δ ≤ U b ∧ order D δ ≤ V b :=
    ⟨order_fits hD hδ (th b).1, order_fits hD hδ (th b).2.1⟩
  obtain ⟨lo, hi⟩ := hash_bounds ρ U V a hk δ hδ.le ht ht' hc
    (fun b => (th b).2.2.1) (fun b => (th b).2.2.2)
  have hsum : (∑ b, (tail N (N - k) (positions ρ b).card (U b) (order D δ) +
      tail N k (positions ρ b).card (V b) (order D δ))) ≤ ε := by
    let e := exp (-(δ ^ 2 * D / (8 * (4 * C + 3))))
    calc
      _ ≤ ∑ _b : A, (e + e) := by
        refine sum_le_sum fun b _ => ?_
        have hs : (positions ρ b).card ≤ N := by
          simpa using card_le_univ (positions ρ b)
        exact add_le_add
          (tail_exp (by omega) (Nat.sub_le N k) hs hC hD hδ hδ1 hbig (hscale b)
            ht' ht2 (th b).1)
          (tail_exp (by omega) hk.le hs hC hD hδ hδ1 hbig (hscale b)
            ht ht2 (th b).2.1)
      _ = ε := by rw [sum_const, card_univ, nsmul_eq_mul]; dsimp [e, ε]; ring
  exact ⟨(sub_le_sub_left hsum _).trans lo, hi.trans (add_le_add_right hsum _)⟩

/-- With both fractions at least `1/C`, the multiplicity and order conditions
in `hash_rate` follow from balance, δ C ≤ 4, and δ D ≥ 8. -/
theorem hash_central {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (ρ : Fin N → A) (a : A) (hk : k < N)
    (hd : D = ((N - k : ℕ) : ℝ) / Fintype.card A)
    (hC : 0 ≤ C) (hlo : (N : ℝ) ≤ C * k) (hhi : (N : ℝ) ≤ C * ↑(N - k : ℕ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsmall : δ * C ≤ 4) (hbig : 8 ≤ δ * D)
    (hbal : ∀ b, |((positions ρ b).card : ℝ) - (N : ℝ) / Fintype.card A| ≤ 1) :
    let ε := 2 * (Fintype.card A : ℝ) * exp (-(δ ^ 2 * D / (8 * (4 * (C + 1) + 3))))
    (1 - δ) / (Fintype.card A : ℝ) - ε ≤ probability ρ (k + 1) a ∧
      probability ρ (k + 1) a ≤ (1 + δ) / (Fintype.card A : ℝ) + ε := by
  have hm : 0 < Fintype.card A := Fintype.card_pos
  have hr : (0 : ℝ) < ↑(N - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 < D := by rw [hd]; positivity
  refine hash_rate ρ a hk hd (add_nonneg hC zero_le_one) hδ hδ1 hbig ?_ hbal ?_
  · have hD' : D ≤ (N : ℝ) :=
      (hd.trans_le (div_le_self hr.le (Nat.one_le_cast.mpr hm))).trans
        (Nat.cast_le.mpr (Nat.sub_le N k))
    have h : δ * D ≤ 4 * k := by
      calc
        _ ≤ δ * (C * k) := mul_le_mul_of_nonneg_left (hD'.trans hlo) hδ.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith [order_le hD hδ])
  · intro b
    have hdiv : (N : ℝ) / Fintype.card A ≤ C * D := by
      rw [hd, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hhi (Nat.cast_nonneg _)
    linarith [(abs_le.mp (hbal b)).2, mul_le_of_le_one_left hD.le hδ1]

#print axioms numerator
#print axioms base
#print axioms power
#print axioms order_lower
#print axioms tail_exp
#print axioms thresholds
#print axioms hash_rate
#print axioms hash_central

end Dasef.MarkerRate
