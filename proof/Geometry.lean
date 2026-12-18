import Mixed
import Injection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From the signed table curvature to the projected overlap

I indexes ordinary blocks, Q the letters, Z any additional coordinates with
zero displacement. The negative term from the letter margins subtracts the
inner product of the two block means, multiplied by the block count.
-/

noncomputable section

namespace Dasef.Geometry

open Finset Projection
open scoped InnerProductSpace

abbrev Index (I Q Z : Type) := (I × Q) ⊕ Z ⊕ Q

variable {I Q Z : Type}

/-- Log-factorials of cell entries have positive sign in the negative log
mass. Those of letter margins have negative sign. -/
def sign : Index I Q Z → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => -1))

/-- The common main-cell reference count is L. The reference count of each
margin is the number of main blocks times L. -/
def mean [Fintype I] (L : ℝ) (z : Z → ℝ) : Index I Q Z → ℝ :=
  Sum.elim (fun _ => L) (Sum.elim z (fun _ => Fintype.card I * L))

/-- Lift an integer table increment to all cells and margins. -/
def move (Z : Type) [Fintype I] (a : I × Q → ℤ) : Index I Q Z → ℤ :=
  Sum.elim a (Sum.elim (fun _ => 0) (fun j => ∑ i, a (i, j)))

theorem sign_bound (i : Index I Q Z) : |sign i| ≤ 1 := by
  rcases i with i | i | i <;> simp [sign]

theorem mean_pos [Fintype I] [Nonempty I] {L : ℝ} (hL : 0 < L)
    {z : Z → ℝ} (hz : ∀ j, 0 < z j) (i : Index I Q Z) : 0 < mean L z i := by
  rcases i with i | i | i
  · exact hL
  · exact hz i
  · change 0 < (Fintype.card I : ℝ) * L
    positivity

variable [Fintype Q]

/-- Divide each coordinate of an integer move by the common square-root scale. -/
def encode (L : ℝ) : (Q → ℤ) →+ EuclideanSpace ℝ Q where
  toFun a := WithLp.toLp 2 (fun j => (a j : ℝ) / Real.sqrt L)
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp [add_div]

/-- The normalized main table, one vector per block. -/
def rows (L : ℝ) (a : I × Q → ℤ) (i : I) : EuclideanSpace ℝ Q :=
  encode L (fun j => a (i, j))

private theorem inner_encode {L : ℝ} (hL : 0 < L) (a b : Q → ℤ) :
    ⟪encode L a, encode L b⟫_ℝ = ∑ j, (a j : ℝ) * b j / L := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply]
  change (a j : ℝ) / Real.sqrt L * ((b j : ℝ) / Real.sqrt L) = _
  rw [div_mul_div_comm, Real.mul_self_sqrt hL.le]

variable [Fintype I] [Nonempty I]

private theorem centered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : I → E) :
    pairing (project v) (project w) =
      pairing v w - (Fintype.card I : ℝ)⁻¹ * ⟪∑ i, v i, ∑ i, w i⟫_ℝ := by
  have h (u : I → E) : pairing u (project w) =
      pairing u w - (Fintype.card I : ℝ)⁻¹ * ⟪∑ i, u i, ∑ i, w i⟫_ℝ := by
    simp only [pairing, project, inner_sub_right, sum_sub_distrib, real_inner_smul_right,
      ← mul_sum, ← sum_inner]
  rw [h, sum_project, inner_zero_left, mul_zero, sub_zero]
  simp only [pairing, project, inner_sub_left, sum_sub_distrib, real_inner_smul_left,
    ← mul_sum, ← inner_sum]

/-- The signed leading term is precisely the Euclidean inner product of
centered arrays. The two column sums need not coincide. -/
theorem leading_eq [Fintype Z] {L : ℝ} (hL : 0 < L) (z : Z → ℝ)
    (a b : I × Q → ℤ) :
    Curvature.leading sign (mean L z) (move Z a) (move Z b) =
      pairing (project (rows L a)) (project (rows L b)) := by
  rw [centered, Curvature.leading, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [sign, move, mean, Sum.elim_inl, Sum.elim_inr, one_mul, Int.cast_zero,
    zero_mul, zero_div, sum_const_zero, zero_add, pairing, rows, ← map_sum,
    inner_encode hL, Finset.sum_apply]
  rw [sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The outer Euclidean product in the transport argument is definitionally
the sum of the blockwise inner products. -/
theorem leading_inner [Fintype Z] {L : ℝ} (hL : 0 < L) (z : Z → ℝ)
    (a b : I × Q → ℤ) :
    Curvature.leading sign (mean L z) (move Z a) (move Z b) =
      ⟪WithLp.toLp 2 (project (rows L a)), WithLp.toLp 2 (project (rows L b))⟫_ℝ :=
  leading_eq hL z a b

/-- Read the move bound directly from integer coordinates. -/
theorem norm_encode_sq {L : ℝ} (hL : 0 < L) (a : Q → ℤ) :
    ‖encode L a‖ ^ 2 = (∑ j, (a j : ℝ) ^ 2) / L := by
  rw [← real_inner_self_eq_norm_sq, inner_encode hL, sum_div]
  simp only [sq]

/-- The common displacement for any fixed total integer move vector. -/
def displacement (I : Type) [Fintype I] (L : ℝ) (a : Q → ℤ) : EuclideanSpace ℝ Q :=
  (scale I)⁻¹ • encode L a

omit [Nonempty I] in
theorem norm_displacement_sq {L : ℝ} (hL : 0 < L) (a : Q → ℤ) :
    ‖displacement I L a‖ ^ 2 =
      (∑ j, (a j : ℝ) ^ 2) / (Fintype.card I * L) := by
  rw [displacement, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    norm_encode_sq hL, scale, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

section Draws

variable {G R S P : Type} {M : P → S → Type}
  [Fintype S] [∀ p i, Fintype (M p i)] [DecidableEq G] [DecidableEq R]

/-- Integer block increments produced by an actual packing and assignment. -/
def entries (D : Type) (w : ∀ p, (Σ i, M p i) → Q → ℤ) (x : Draw G R M) :
    Block G D R × Q → ℤ :=
  fun b => raw D (w x.1) x.2 b.1 b.2

/-- Normalize the individual moves before placing them. -/
def normalized (L : ℝ) (w : ∀ p, (Σ i, M p i) → Q → ℤ) :
    ∀ p, (Σ i, M p i) → EuclideanSpace ℝ Q :=
  fun p m => encode L (w p m)

omit [Fintype Q] in
/-- A common integer move sum implies the displacement hypothesis for
the mixed exponential tests. -/
theorem sum_normalized (L : ℝ) (w : ∀ p, (Σ i, M p i) → Q → ℤ)
    (p : P) {a : Q → ℤ} (h : ∑ m, w p m = a) :
    ∑ m, normalized L w p m = scale I • displacement I L a := by
  have hs : scale I ≠ 0 := by unfold scale; positivity
  rw [displacement, smul_inv_smul₀ hs, ← h, map_sum]
  rfl

/-- Integer assignment then normalization gives the same array as normalizing
each move and then assigning. The excluded groups stay at zero. -/
theorem rows_entries (D : Type) (L : ℝ)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (x : Draw G R M) :
    rows L (entries D w x) = raw D (normalized L w x.1) x.2 := by
  funext b
  change encode L (raw D (w x.1) x.2 b) = _
  cases b with
  | inr _ => exact map_zero (encode L)
  | inl b =>
    change encode L (load (w x.1) x.2 b) = load (normalized L w x.1) x.2 b
    rw [load, load, map_sum]
    refine sum_congr rfl fun m _ => ?_
    split <;> simp [normalized]

/-- In the notation of the mixed packing law, the leading term is exactly
the inner product of the two vectors used in the moment bound. -/
theorem leading_draws (D : Type) [Fintype D] [Fintype G] [Fintype R]
    [Nonempty G] [Nonempty R] [Fintype Z] {L : ℝ} (hL : 0 < L) (z : Z → ℝ)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (x y : Draw G R M) :
    Curvature.leading sign (mean L z) (move Z (entries D w x)) (move Z (entries D w y)) =
      ⟪WithLp.toLp 2 (shifts G D R (normalized L w) x),
        WithLp.toLp 2 (shifts G D R (normalized L w) y)⟫_ℝ := by
  rw [leading_inner hL, rows_entries, rows_entries]
  rfl

/-- A certificate for every mixed difference on a cube of actual draws.
The inputs are the reference counts, a window with room for the shifts, a
common magnitude bound and the scalar sum bounding the curvature error. -/
theorem mixed_draws (D : Type) [Fintype D] [Fintype G] [Fintype R]
    [Nonempty G] [Nonempty R] [Fintype Z] {L : ℝ} (hL : 0 < L) (z : Z → ℝ)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) {ι : Type*} (a : ι → Draw G R M)
    (C : ℝ) (ρ : Index (Block G D R) Q Z → ℝ)
    (x : Index (Block G D R) Q Z → ℤ) (T : Finset ι) {t : ℕ} {A δ : ℝ}
    (hz : ∀ j, 0 < z j) (hρ : ∀ j, 0 ≤ ρ j)
    (hr : ∀ j, 2 * ρ j ≤ mean L z j) (hA : 0 ≤ A) (ht : T.card ≤ t + 2)
    (hx : ∀ j, |(x j : ℝ) - mean L z j| ≤ ρ j - ((t : ℝ) + 2) * A)
    (hd : ∀ k ∈ T, ∀ j, |(move Z (entries D w (a k)) j : ℝ)| ≤ A)
    (hb : (∑ j, 2 * A ^ 2 * ρ j / (mean L z j) ^ 2) ≤ δ) :
    Transport.Mixed (Curvature.potential C sign) x
      (fun k => move Z (entries D w (a k)))
      (fun k => WithLp.toLp 2 (shifts G D R (normalized L w) (a k))) T δ := by
  refine Curvature.transport_mixed C sign (mean L z) ρ x _ _ T sign_bound
    (mean_pos hL hz) hρ hr hA ht hx hd ?_ ?_
  · exact fun i _ j _ _ => leading_draws D hL z w (a i) (a j)
  · exact fun i hi j hj _ =>
      (Curvature.budget_le _ _ _ _ hρ (hd i hi) (hd j hj)).trans hb

end Draws

#print axioms sign_bound
#print axioms mean_pos
#print axioms leading_eq
#print axioms leading_inner
#print axioms norm_encode_sq
#print axioms norm_displacement_sq
#print axioms sum_normalized
#print axioms rows_entries
#print axioms leading_draws
#print axioms mixed_draws

end Dasef.Geometry
