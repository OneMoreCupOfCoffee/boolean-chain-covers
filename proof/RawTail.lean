import SupportedTail
import Operations

/-! Finite lower tail for the raw binomial product measured against the original layer.
We reserve half the gap for the residual marker moves. -/
noncomputable section
namespace Dasef.Finite
open Finset Projection Bridge Geometry Gaussian Moments Combine Curvature Real LayerBound

variable {G D R P S Q ι : Type} [Fintype S] [DecidableEq S]
    [Fintype G] [Fintype D] [Fintype R] [Fintype P] [Fintype Q] [DecidableEq Q]
    [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq D] [DecidableEq R]
    [Fintype ι] [DecidableEq ι]
    {M : P → S → Type} [∀ p i, Fintype (M p i)] [∀ p, Nonempty (Assignment G R (M p))]

theorem raw_tail
    (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2 * m)
    (q : P → ℝ) (hq : ∑ p, q p = 1) (hq₀ : ∀ p, 0 ≤ q p)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (u : Q → ℤ)
    (hw : ∀ p i, ∑ j, w p i j = 0)
    (hu : ∀ p, ∑ i, w p i = u)
    (op : ∀ p, (Σ i, M p i) → Q × Q × ℕ)
    (hop : ∀ p i, Ratios.Describes (w p i) (some (op p i)))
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
             ρ j - ((V.card : ℝ) + 2) * H)
    (post start : Q → ℕ) (hpost : ∀ j, (marg j : ℤ) + u j = post j)
    (hε1 : ε ≤ 1)
    (hres : 1 - ε ≤ (Nat.multinomial univ post : ℝ) / Nat.multinomial univ start) :
    let W := exp (((V.card : ℝ) * ((Fintype.card (Block G D R) : ℝ) * A ^ 2 + 1)) ^ 2)
    let η := lost Q size τ
    (∑ T ∈ Layers.tables size marg,
      if (∑ s, weights G R M q s * ∏ i,
          Ratios.factor (T (some i)) (Ratios.operation D op s i)) ≤
          (1 - 2*ε) * Nat.multinomial univ start / Nat.multinomial univ marg
      then Layers.weight marg T else 0) ≤
      (cost V * (r ^ m * cap V C B) + 2 ^ V.card *
        (W * (η + (exp ((V.card : ℝ)^2 * δ) - 1)))) / ε ^ (2*m) + η + η := by
  classical
  intro W η
  have hshift (s : Draw G R M) : Support.Shift marg post (step G D R w s) := by
    obtain ⟨hrow,hcol,ht⟩ := Shifts.step_sums G D R w u hw hu s
    exact ⟨hrow,fun j => (hcol j).trans (ht j).symm,
      fun j => by rw [ht, hpost]⟩
  have he := Ratios.supported_event (weights G R M q) size marg post (entries D w)
    (Ratios.operation D op) hshift (Ratios.describes_entries D w op hop) (1 - ε)
  have ht := supported_tail V hm hV q hq hq₀ w u hw hu L hL z hz hA hW hr hr1 hc hb
    hmean hvar size marg htot ρ hρ hwin hH hδ hτ hε hd hbudget hn hcenter
  have hs : (0:ℝ) < Nat.multinomial univ start := by exact_mod_cast Nat.multinomial_pos _ _
  have hcut : (1 - 2*ε) * Nat.multinomial univ start / (Nat.multinomial univ marg : ℝ) ≤
      (1 - ε) * Nat.multinomial univ post / Nat.multinomial univ marg := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr' := (le_div_iff₀ hs).mp hres
    calc
      _ ≤ (1 - ε)*(1 - ε) * (Nat.multinomial univ start : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) hs.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr' (by linarith)
  refine le_trans ?_ (le_trans he.symm.le ht)
  refine sum_le_sum fun T _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (h.trans hcut)).elim
  · unfold Layers.weight
    positivity
  · exact le_rfl

#print axioms raw_tail
end Dasef.Finite
