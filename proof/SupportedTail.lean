import Finite
import Supported

/-! Probability bound for the actual zero-extended likelihoods. -/
noncomputable section
namespace Dasef.Finite
open Finset Projection Bridge Geometry Gaussian Moments Combine Curvature Real LayerBound

variable {G D R P S Q ι : Type} [Fintype S] [DecidableEq S]
    [Fintype G] [Fintype D] [Fintype R] [Fintype P] [Fintype Q] [DecidableEq Q]
    [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq D] [DecidableEq R]
    [Fintype ι] [DecidableEq ι]
    {M : P → S → Type} [∀ p i, Fintype (M p i)] [∀ p, Nonempty (Assignment G R (M p))]

theorem supported_tail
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
        Supported.ratio (energy G D R Q b) x (step G D R w s)) ≤ 1 - ε
        then exp (-energy G D R Q b x) else 0) ≤
      (cost V * (r ^ m * cap V C B) + 2 ^ V.card *
        (W * (η + (exp ((V.card : ℝ)^2 * δ) - 1)))) / ε ^ (2*m) + η + η := by
  classical
  intro W F b η
  have hext := likelihood V hm hV q hq hq₀ w u hw hu L hL z hz hA hW hr hr1 hc hb
    hmean hvar size marg htot ρ hρ hwin hH hδ hτ hε hd hbudget hn hcenter
  exact Supported.pay (energy G D R Q b) (weights G R M q) (step G D R w)
    F (Typical.centerState size marg) (Support.normalized size marg htot)
    (Typical.mass size marg htot hτ) (by
      intro a j
      have h := hcenter 0 (Nat.zero_le _) marg (fun j => by simp) j
      have hm' := neg_le_abs (Typical.centerState size marg j - Geometry.mean L z j)
      have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) V.card) hH
      linarith [hwin j, hρ j, hd a j]) hext

#print axioms supported_tail
end Dasef.Finite
