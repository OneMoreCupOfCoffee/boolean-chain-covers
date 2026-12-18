import Selection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Superpolynomial control of the one-sided endpoint test exceptions

The table may change with n. One choice of tables works simultaneously for
every polynomial rate. The number of tests and the cost of exceptional words
may each grow polynomially, with unrelated exponents.

For Appendix B §4, take the words to be all q^n words, the table law to be
the joint law of all random orientations, and each test to be an upperTest
or lowerTest from Selection. The tests may share randomness. Use d at least
n^(3/5), h at most C times sqrt n and a deficit n^(-1/40). The bound on the
fraction of failures is the average number of tests per word times at most
exp(-n^(1/20)/(4C)). The theorem select absorbs any fixed polynomial growth
in that average. Its choice of a table is independent of the desired rate.

For the exceptional cost, relative_cost takes the benchmark M, the price L
per bad word and the total exceptional bill. The application must exhibit
the tests and verify their product marginals, bound their average number,
and justify both the charge per failure and the comparison L*q^n/M. This
file does not assume independence across different tests or derive those
application-specific bounds.
-/

noncomputable section
namespace Dasef.SeedDecay

open Finset Real Filter Topology

def deficit (n : ℕ) := (n : ℝ) ^ (-(1 / 40 : ℝ))

theorem deficit_limit : Tendsto deficit atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop

def envelope (C : ℝ) (n : ℕ) := exp (-(1 / (4 * C)) * (n : ℝ) ^ (1 / 20 : ℝ))

/-- The exponent left after the seed count, squared deficit and band size
are combined is 3/5 - 2/40 - 1/2 = 1/20. -/
theorem exponent_bound {C h : ℝ} {n d : ℕ} (hn : 0 < n)
    (hh : 0 < h) (hd : (n : ℝ) ^ (3 / 5 : ℝ) ≤ d) (hw : h ≤ C * √(n : ℝ)) :
    exp (-(d : ℝ) * (deficit n)^2 / (4*h)) ≤ envelope C n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : (n : ℝ) ^ (3 / 5 : ℝ) * (deficit n)^2 =
      (n : ℝ) ^ (1 / 20 : ℝ) * √(n : ℝ) := by
    rw [deficit, ← Real.rpow_mul_natCast hn'.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn',
      ← Real.rpow_add hn']
    norm_num
  rw [envelope, Real.exp_le_exp, neg_mul, neg_div, neg_mul, neg_le_neg_iff]
  calc
    _ = (n : ℝ) ^ (3 / 5 : ℝ) * (deficit n)^2 / (4 * (C * √(n : ℝ))) := by
      rw [he, ← mul_assoc, mul_div_mul_right _ _ (Real.sqrt_pos_of_pos hn').ne']
      ring
    _ ≤ _ := by gcongr

/-- The exponential bound absorbs every fixed real power of n. -/
theorem envelope_limit {C : ℝ} (hC : 0 < C) (r : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)^r * envelope C n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20*r) (1/(4*C))
    (by positivity)).comp h).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, envelope]
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show (1/20:ℝ) * (20*r) = r by ring]

/-- One finite experiment, with the full set of words and tests at this n. -/
structure Trial where
  Ω : Type
  [samples : Fintype Ω]
  law : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ law ω
  normalized : ∑ ω, law ω = 1
  W : Type
  [words : Fintype W]
  positive : 0 < Fintype.card W
  J : W → Type
  [families : ∀ w, Fintype (J w)]
  d : ℕ
  h : ℝ
  band : 0 < h
  tests : ∀ w, J w → Selection.Test law d h

attribute [local instance] Trial.samples Trial.words Trial.families

namespace Trial
variable (T : Trial)

def averageTests : ℝ :=
  (∑ w, (Fintype.card (T.J w) : ℝ)) / (Fintype.card T.W : ℝ)

def fraction (n : ℕ) (ω : T.Ω) : ℝ :=
  ((Selection.badWords T.tests (deficit n) ω).card : ℝ) / Fintype.card T.W

theorem fraction_nonneg (n : ℕ) (ω : T.Ω) : 0 ≤ T.fraction n ω :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem average_le {L : ℝ} (h : ∀ w, (Fintype.card (T.J w) : ℝ) ≤ L) :
    T.averageTests ≤ L := by
  rw [averageTests, div_le_iff₀ (Nat.cast_pos.mpr T.positive), mul_comm]
  exact (sum_le_sum fun w _ => h w).trans (by rw [sum_const, nsmul_eq_mul, card_univ])

/-- Select a table from the actual joint law at a single value of n. -/
theorem choose_table (n : ℕ) :
    ∃ ω, 0 < T.law ω ∧ T.fraction n ω ≤
      T.averageTests * exp (-(T.d : ℝ) * (deficit n)^2 / (4*T.h)) := by
  have hd : 0 ≤ deficit n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨ω, hω, hb⟩ := Selection.exists_table T.tests T.nonnegative T.normalized T.band hd
  refine ⟨ω, hω, ?_⟩
  rw [fraction, averageTests, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

end Trial

/-- For these families one deterministic sequence has superpolynomially
small bad-word fractions. The quantifier on the power follows the choice. -/
theorem select (F : ℕ → Trial) {C A p : ℝ} (hC : 0 < C)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (3 / 5 : ℝ) ≤ (F n).d)
    (hw : ∀ᶠ n : ℕ in atTop, (F n).h ≤ C * √(n : ℝ))
    (ht : ∀ᶠ n : ℕ in atTop, (F n).averageTests ≤ A * (n : ℝ)^p) :
    ∃ pick : ∀ n, (F n).Ω, (∀ n, 0 < (F n).law (pick n)) ∧
      ∀ r : ℝ, Tendsto (fun n : ℕ => (n : ℝ)^r * (F n).fraction n (pick n)) atTop (𝓝 0) := by
  obtain ⟨pick, hp⟩ := Classical.axiomOfChoice (fun n => (F n).choose_table n)
  refine ⟨pick, fun n => (hp n).1, fun r => ?_⟩
  have major := (envelope_limit hC (r+p)).const_mul A
  rw [mul_zero] at major
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ((F n).fraction_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0, hd, hw, ht] with n hn hd' hw' ht'
    have ha : 0 ≤ (F n).averageTests :=
      div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hb := exponent_bound hn (F n).band hd' hw'
    calc
      _ ≤ (n : ℝ)^r * ((A * (n : ℝ)^p) * envelope C n) :=
        mul_le_mul_of_nonneg_left ((hp n).2.trans
          (mul_le_mul ht' hb (Real.exp_pos _).le (ha.trans ht')))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by rw [Real.rpow_add (Nat.cast_pos.mpr hn)]; ring

/-- The normalized price of all exceptional words tends to zero whenever
the charge relative to the bad fraction has at most polynomial growth. -/
theorem exceptional_cost (F : ℕ → Trial) (pick : ∀ n, (F n).Ω)
    (hs : ∀ r : ℝ, Tendsto (fun n : ℕ => (n : ℝ)^r * (F n).fraction n (pick n)) atTop (𝓝 0))
    (bill : ℕ → ℝ) {D q : ℝ}
    (hb : ∀ᶠ n : ℕ in atTop, 0 ≤ bill n ∧
      bill n ≤ D * (n : ℝ)^q * (F n).fraction n (pick n)) :
    Tendsto bill atTop (𝓝 0) := by
  have major := (hs q).const_mul D
  rw [mul_zero] at major
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
    (hb.mono fun _ h => h.1) ?_
  filter_upwards [hb] with n hn
  exact hn.2.trans_eq (mul_assoc _ _ _)

/-- A cost measured in units of a positive benchmark M. Charging at most
L per bad word suffices when L times the entire word population is bounded
by a polynomial times M. The population itself may grow exponentially. -/
theorem relative_cost (F : ℕ → Trial) (pick : ∀ n, (F n).Ω)
    (hs : ∀ r : ℝ, Tendsto (fun n : ℕ => (n : ℝ)^r * (F n).fraction n (pick n)) atTop (𝓝 0))
    (cost M L : ℕ → ℝ) {D q : ℝ}
    (hb : ∀ᶠ n : ℕ in atTop, 0 < M n ∧ 0 ≤ cost n ∧
      cost n ≤ L n * (Selection.badWords (F n).tests (deficit n) (pick n)).card ∧
      L n * Fintype.card (F n).W ≤ D * (n : ℝ)^q * M n) :
    Tendsto (fun n => cost n / M n) atTop (𝓝 0) := by
  refine exceptional_cost F pick hs _ (D := D) (q := q) ?_
  filter_upwards [hb] with n hn
  obtain ⟨hm, hc, hbad, hprice⟩ := hn
  refine ⟨div_nonneg hc hm.le, (div_le_iff₀ hm).mpr (hbad.trans ?_)⟩
  have hw : (Fintype.card (F n).W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F n).positive.ne'
  calc
    _ = L n * Fintype.card (F n).W * (F n).fraction n (pick n) := by
      rw [Trial.fraction, mul_assoc, mul_div_cancel₀ _ hw]
    _ ≤ D * (n : ℝ)^q * M n * (F n).fraction n (pick n) :=
      mul_le_mul_of_nonneg_right hprice ((F n).fraction_nonneg _ _)
    _ = _ := mul_right_comm _ _ _

#print axioms relative_cost
#print axioms deficit_limit
#print axioms exponent_bound
#print axioms envelope_limit
#print axioms Trial.fraction_nonneg
#print axioms Trial.average_le
#print axioms Trial.choose_table
#print axioms select
#print axioms exceptional_cost

end Dasef.SeedDecay
