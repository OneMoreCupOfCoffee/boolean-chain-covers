import Geometry
import Mixed
import Combine
import FiniteTail

/-!
Finite alternative to Appendix C. For an arbitrary distribution on the
packings the conclusion is a lower-tail probability on the *original*
count tables. No Gaussian convergence hypothesis, integrals or overlap
moment hypothesis is used. See the ledger for the table-mass hypotheses.
-/
noncomputable section
namespace Dasef.Bridge
open Finset Projection Geometry Gaussian Moments Combine Curvature
open scoped RealInnerProductSpace

variable {G D R P S Q ι : Type} [Fintype S] [DecidableEq S]
    [Fintype G] [Fintype D] [Fintype R] [Fintype P] [Fintype Q]
    [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq R]
    [Fintype ι] [DecidableEq ι]
    {M : P → S → Type} [∀ p i, Fintype (M p i)] [∀ p, Nonempty (Assignment G R (M p))]

abbrev J (G D R Q : Type) := Geometry.Index (Block G D R) Q Q

def step (G D R : Type) [Fintype G] [Fintype D] [Fintype R] [DecidableEq G] [DecidableEq R]
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (x : Draw G R M) : J G D R Q → ℤ :=
  move Q (entries D w x)

def energy (G D R Q : Type) [Fintype G] [Fintype D] [Fintype R] [Fintype Q]
    (offset : ℝ) : (J G D R Q → ℤ) → ℝ := potential offset Geometry.sign

theorem finite_injection_bound
    (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2 * m)
    (q : P → ℝ) (hq : ∑ p, q p = 1) (hq₀ : ∀ p, 0 ≤ q p)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (u : Q → ℤ)
    (hu : ∀ p, ∑ i, w p i = u)
    (L : ℝ) (hL : 0 < L) (z : Q → ℝ) (hz : ∀ j, 0 < z j)
    {A : ℝ} (hA : 0 ≤ A) (hW : ∀ p i, ‖normalized L w p i‖ ≤ A)
    {r C B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hmean : |‖displacement (Block G D R) L u‖ ^ 2 * Fintype.card D / Fintype.card G| ≤ C * r)
    (hvar : (Fintype.card S : ℝ) * (4 * Fintype.card R * A ^ 2) ^ 2 ≤ B * r ^ 2)
    (good : Finset (J G D R Q → ℤ)) (offset : ℝ)
    (ρ : J G D R Q → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hwin : ∀ j, 2 * ρ j ≤ Geometry.mean L z j)
    {H δ η W ε : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : 0 < ε)
    (hx : ∀ x ∈ good, ∀ j, |(x j : ℝ) - Geometry.mean L z j| ≤
       ρ j - ((V.card : ℝ) + 2) * H)
    (hd : ∀ a j, |(step G D R w a j : ℝ)| ≤ H)
    (hbudget : ∀ a b, budget (Geometry.mean L z) ρ (step G D R w a) (step G D R w b) ≤ δ)
    (hmax : ∀ T ⊆ V, ∀ a : ι → Draw G R M,
       Real.exp (cross ((vectors G D R (normalized L w)) ∘ a) T) ≤ W)
    (hshift : ∀ T ⊆ V, ∀ a : ι → Draw G R M,
       (∑ x ∈ good, Real.exp (-energy G D R Q offset
          (x + ∑ i ∈ T, step G D R w (a i)))) ∈ Set.Icc (1-η) 1) :
    (∑ x ∈ good, if (∑ s, weights G R M q s *
        Transport.ratio (energy G D R Q offset) x (step G D R w s)) ≤ 1 - ε
        then Real.exp (-energy G D R Q offset x) else 0) ≤
      (cost V * (r ^ m * cap V C B) + 2 ^ V.card *
        (W * (η + (Real.exp ((V.card : ℝ)^2 * δ) - 1)))) / ε ^ (2*m) := by
  classical
  have hw : ∀ p, ∑ i, normalized L w p i =
      scale (Block G D R) • displacement (Block G D R) L u :=
    fun p => sum_normalized L w p (hu p)
  have t : ∀ k, m ≤ k → k ≤ (V.powersetCard 2).card →
      Test (weights G R M q) (vectors G D R (normalized L w)) k r (cap V C B) :=
    fun k _ hk => Combine.tests hq hq₀ hw hA hW hr hc hb hmean hvar V k hk
  refine FiniteTail.table_bound (weights_total G R M q hq) (weights_nonneg G R M q hq₀)
    V hm hV hr hr1 (show 0 ≤ cap V C B by unfold cap; positivity) t
    good (energy G D R Q offset) (step G D R w) hδ hη hε hmax hshift ?_
  intro T hT a x hxt
  refine transport_mixed offset Geometry.sign (Geometry.mean L z) ρ x
    ((step G D R w) ∘ a) ((vectors G D R (normalized L w)) ∘ a) T
    sign_bound (mean_pos hL hz) hρ hwin hH
    (show T.card ≤ V.card + 2 by have := card_le_card hT; omega) (hx x hxt)
    (fun k _ j => hd (a k) j) ?_ (fun i _ j _ _ => hbudget (a i) (a j))
  intro i _ j _ _
  exact leading_draws D hL z w (a i) (a j)

#print axioms finite_injection_bound
end Dasef.Bridge
