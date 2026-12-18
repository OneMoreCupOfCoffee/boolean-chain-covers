import Shifts
import LayerBound
import Cap
import Rates

/-! The probability estimate with finite, numerical conditions only.
All packing choices can be correlated. The conditional law given a packing
injects its slots and their moves uniformly without replacement.
-/
noncomputable section
namespace Dasef.Finite
open Finset Projection Bridge Geometry Gaussian Moments Combine Curvature Real LayerBound

variable {G D R P S Q ι : Type} [Fintype S] [DecidableEq S]
    [Fintype G] [Fintype D] [Fintype R] [Fintype P] [Fintype Q] [DecidableEq Q]
    [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq D] [DecidableEq R]
    [Fintype ι] [DecidableEq ι]
    {M : P → S → Type} [∀ p i, Fintype (M p i)] [∀ p, Nonempty (Assignment G R (M p))]

theorem likelihood
    (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2 * m)
    (q : P → ℝ) (hq : ∑ p, q p = 1) (hq₀ : ∀ p, 0 ≤ q p)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (u : Q → ℤ)
    (hw : ∀ p i, ∑ j, w p i j = 0)
    (hu : ∀ p, ∑ i, w p i = u)
    (L : ℝ) (hL : 0 < L) (z : Q → ℝ) (hz : ∀ j, 0 < z j)
    {A : ℝ} (hA : 0 ≤ A) (hW : ∀ p i, ‖normalized L w p i‖ ≤ A)
    {r C B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hmean : |‖displacement (Block G D R) L u‖ ^ 2 * Fintype.card D / Fintype.card G| ≤ C * r)
    (hvar : (Fintype.card S : ℝ) * (4 * Fintype.card R * A ^ 2) ^ 2 ≤ B * r ^ 2)
    (size : Option (Block G D R) → ℕ) (marg : Q → ℕ)
    (htot : ∑ j, marg j = ∑ b, size b)
    (ρ : J G D R Q → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hwin : ∀ j, 2 * ρ j ≤ Geometry.mean L z j)
    {H δ τ ε : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hε : 0 < ε)
    (hd : ∀ a j, |(step G D R w a j : ℝ)| ≤ H)
    (hbudget : (∑ j, 2 * H ^ 2 * ρ j / (Geometry.mean L z j) ^ 2) ≤ δ)
    (hn : ∀ k : ℕ, k ≤ V.card → ∀ j, 0 ≤ (marg j : ℤ) + k * u j)
    (hcenter : ∀ k : ℕ, k ≤ V.card → ∀ m' : Q → ℕ,
       (∀ j, (m' j : ℤ) = (marg j : ℤ) + k * u j) →
       ∀ j, τ + |Typical.centerState size m' j - Geometry.mean L z j| + V.card * H ≤
             ρ j - ((V.card : ℝ) + 2) * H) :
    let W := exp (((V.card : ℝ) * ((Fintype.card (Block G D R) : ℝ) * A ^ 2 + 1)) ^ 2)
    let F := Support.states size marg
    let b := TableMass.offset size
    let η := lost Q size τ
    (∑ x ∈ F, if (∑ s, weights G R M q s *
        Transport.ratio (energy G D R Q b) x (step G D R w s)) ≤ 1 - ε
        then exp (-energy G D R Q b x) else 0) ≤
      (cost V * (r ^ m * cap V C B) + 2 ^ V.card *
        (W * (η + (exp ((V.card : ℝ)^2 * δ) - 1)))) / ε ^ (2*m) + η := by
  classical
  have hnorm : ∀ p, ∑ i, normalized L w p i =
      scale (Block G D R) • displacement (Block G D R) L u :=
    fun p => sum_normalized L w p (hu p)
  refine layer_tail V hm hV q hq hq₀ w u hu L hL z hz hA hW hr hr1 hc hb
    hmean hvar size marg htot ρ hρ hwin hH hδ hτ hε hd
    (fun a b => (budget_le _ _ _ _ hρ (hd a) (hd b)).trans hbudget)
    (cross_cap hnorm hA hW V) ?_
  intro T hT a
  obtain ⟨m',hm',ht,he⟩ := Shifts.partial_shift G D R size marg htot w u hw hu V hn T hT a
  refine ⟨m',hm',ht,?_⟩
  intro j
  have hsum := Shifts.abs_partial hT hH (d := fun i => step G D R w (a i))
    (fun i => hd (a i)) j
  exact ⟨hsum,(add_le_add_right hsum _).trans (hcenter _ (card_le_card hT) m' he j)⟩

#print axioms likelihood
end Dasef.Finite
