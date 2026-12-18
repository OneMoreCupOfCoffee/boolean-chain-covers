import Combine

/-! A uniform bound on the ideal exponential factor that multiplies the
finite transport error, for every subset of labels and every assignment. -/

noncomputable section

namespace Dasef.Combine

open Finset Projection Gaussian
open scoped InnerProductSpace

variable {G D R P S : Type} [Fintype S] [Fintype G] [Fintype D] [Fintype R]
  [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq R]
  {M : P → S → Type} [∀ p i, Fintype (M p i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : ∀ p, (Σ i, M p i) → E} {Δ : E}
  (hw : ∀ p, ∑ m, w p m = scale (Block G D R) • Δ)
  {A : ℝ} (hA : 0 ≤ A) (hW : ∀ p m, ‖w p m‖ ≤ A)

include hw hA hW

/-- Centering an array removes the nonnegative squared displacement. -/
theorem vector_norm_sq (x : Draw G R M) :
    ‖vectors G D R w x‖ ^ 2 ≤ (Fintype.card (Block G D R) : ℝ) * A ^ 2 := by
  let u := Projection.raw D (w x.1) x.2
  have hu : ∑ b, u b = scale (Block G D R) • Δ :=
    (sum_raw D (w x.1) x.2).trans (hw x.1)
  have hnorm (b : Block G D R) : ‖u b‖ ≤ A := by
    cases b with
    | inl b => exact norm_load_le _ _ hA (hW x.1) b
    | inr b => simpa [u, Projection.raw] using hA
  rw [← real_inner_self_eq_norm_sq]
  change pairing (project u) (project u) ≤ _
  rw [projected_overlap hu hu]
  calc
    _ ≤ pairing u u := sub_le_self _ (sq_nonneg _)
    _ ≤ ∑ _b : Block G D R, A ^ 2 := by
      refine sum_le_sum fun b _ => ?_
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm b) _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The constant only needs the full index size and a single-move bound. -/
theorem cross_cap {ι : Type*} (V T : Finset ι) (hT : T ⊆ V) (a : ι → Draw G R M) :
    Real.exp (cross (vectors G D R w ∘ a) T) ≤
      Real.exp (((V.card : ℝ) * ((Fintype.card (Block G D R) : ℝ) * A ^ 2 + 1)) ^ 2) := by
  let v := vectors G D R w ∘ a
  let K := (Fintype.card (Block G D R) : ℝ) * A ^ 2 + 1
  have hk : 0 ≤ K := by unfold K; positivity
  have hnorm (i : ι) : ‖v i‖ ≤ K := by
    have h : ‖v i‖ ^ 2 ≤ K - 1 := by
      rw [show K - 1 = (Fintype.card (Block G D R) : ℝ) * A ^ 2 by unfold K; ring]
      exact vector_norm_sq hw hA hW (a i)
    nlinarith [sq_nonneg (‖v i‖ - 1)]
  have hsum : ‖∑ i ∈ T, v i‖ ≤ (V.card : ℝ) * K := by
    calc
      _ ≤ ∑ _i ∈ T, K :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => hnorm i)
      _ = (T.card : ℝ) * K := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hT) hk
  have hpos : 0 ≤ ∑ i ∈ T, ‖v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.exp_le_exp]
  change (‖∑ i ∈ T, v i‖ ^ 2 - ∑ i ∈ T, ‖v i‖ ^ 2) / 2 ≤ ((V.card : ℝ) * K) ^ 2
  linarith [pow_le_pow_left₀ (norm_nonneg _) hsum 2, sq_nonneg ((V.card : ℝ) * K)]

#print axioms vector_norm_sq
#print axioms cross_cap

end Dasef.Combine
