import Injection
import Moments
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Assemble uniform group and subblock injections, arbitrary mixtures of
packings, projection, centering and Markov. No input moment bounds remain. -/
noncomputable section
namespace Dasef.Combine
open Finset MeasureTheory Projection Gaussian Moments
open scoped RealInnerProductSpace

variable {G D R P S : Type} [Fintype S] [DecidableEq S] [Fintype G] [Fintype D] [Fintype R]
  [Fintype P] [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq R]
  {M : P → S → Type} [∀ p i, Fintype (M p i)] [∀ p, Nonempty (Assignment G R (M p))]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Field (G D R : Type) (E : Type*) := PiLp 2 (fun _ : Block G D R => E)

def vectors (G D R : Type) [Fintype G] [Fintype D] [Fintype R] [DecidableEq G] [DecidableEq R]
    (w : ∀ p, (Σ i, M p i) → E) (x : Draw G R M) : Field G D R E :=
  WithLp.toLp 2 (shifts G D R w x)

def cap (V : Finset ι) (C B : ℝ) : ℝ :=
  2 * Real.exp ((V.powersetCard 2).card * C + ((V.powersetCard 2).card : ℝ)^2 * B / 2)

variable {q : P → ℝ} {w : ∀ p, (Σ i, M p i) → E} {Δ : E}
    (hq : ∑ p, q p = 1) (hq₀ : ∀ p, 0 ≤ q p)
    (hw : ∀ p, ∑ m, w p m = scale (Block G D R) • Δ)
    {A : ℝ} (hA : 0 ≤ A) (hW : ∀ p m, ‖w p m‖ ≤ A)
    {r C B : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hmean : |‖Δ‖ ^ 2 * Fintype.card D / Fintype.card G| ≤ C * r)
    (hvar : (Fintype.card S : ℝ) * (4 * Fintype.card R * A ^ 2) ^ 2 ≤ B * r ^ 2)

include hq hq₀ hw hA hW hr hc hb hmean hvar

omit [Fintype ι] [DecidableEq ι] in
theorem tests (V : Finset ι) (k : ℕ) (hk : k ≤ (V.powersetCard 2).card) :
    Test (weights G R M q) (vectors G D R w) k r (cap V C B) := by
  intro x
  have h := mixed_tests G D R M q w hq hq₀ hw hA hW hr hmean hvar k x
  apply le_trans h
  unfold cap
  gcongr

theorem gaussian_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Field G D R E} (hX : NormalProjections X μ)
    (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2*m)
    (hr1 : r ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | mixture (weights G R M q) (vectors G D R w) (X ω) ≤ 1 - ε} ≤
      cost V * (r ^ m * cap V C B) / ε ^ (2*m) := by
  exact lower_tail hX (weights_total G R M q hq) (weights_nonneg G R M q hq₀)
    V hm hV hr hr1 (show 0 ≤ cap V C B by unfold cap; positivity)
    (fun k _ hk => tests hq hq₀ hw hA hW hr hc hb hmean hvar V k hk) hε

/-- Setting the concentration scale to the fourth power of the tail
threshold eliminates half of the power in the denominator. -/
theorem power_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Field G D R E} (hX : NormalProjections X μ)
    (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2*m)
    (hr1 : r ≤ 1) {ε : ℝ} (hε : 0 < ε) (heq : r = ε^4) :
    μ.real {ω | mixture (weights G R M q) (vectors G D R w) (X ω) ≤ 1 - ε} ≤
      cost V * cap V C B * ε ^ (2*m) := by
  apply le_trans (gaussian_tail hq hq₀ hw hA hW hr hc hb hmean hvar hX V hm hV hr1 hε)
  rw [heq, div_le_iff₀ (pow_pos hε _), ← pow_mul,
    show 4*m = 2*m + 2*m by omega, pow_add]
  exact le_of_eq (by ring)

#print axioms tests
#print axioms gaussian_tail
#print axioms power_tail

end Dasef.Combine
