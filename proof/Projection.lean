import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite projection and conditional overlap in Appendix C, §§2–3

The input to the likelihood identity is the proposed limiting Gaussian field,
evaluated pointwise. The assignment calculation uses actual finite injections.
-/

noncomputable section

namespace Dasef.Projection

open scoped InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Centering

variable {I : Type*} [Fintype I]

/-- Square root of the number of blocks, including excluded blocks. -/
def scale (I : Type*) [Fintype I] : ℝ := Real.sqrt (Fintype.card I)

private theorem scale_sq (I : Type*) [Fintype I] :
    (scale I) ^ 2 = (Fintype.card I : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

private theorem scale_ne (I : Type*) [Fintype I] [Nonempty I] : scale I ≠ 0 := by
  unfold scale
  positivity

/-- Removing the block mean projects onto the subspace of zero-sum arrays. -/
def project (v : I → E) (b : I) : E :=
  v b - (Fintype.card I : ℝ)⁻¹ • ∑ i, v i

/-- The sum of the blockwise real inner products. -/
def pairing (v w : I → E) : ℝ := ∑ b, ⟪v b, w b⟫_ℝ

/-- The field on the affine sum constraint of the proposed normal limit. -/
def shifted (θ : E) (Z : I → E) (b : I) : E := project Z b + (scale I)⁻¹ • θ

/-- The exponential likelihood at a given field. -/
def likelihood (v X : I → E) : ℝ := Real.exp (pairing v X - pairing v v / 2)

variable [Nonempty I]

theorem sum_project (v : I → E) : ∑ b, project v b = 0 := by
  have hs : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [project, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hs, one_smul, sub_self]

theorem project_eq {v : I → E} {Δ : E} (hv : ∑ b, v b = scale I • Δ) (b : I) :
    project v b = v b - (scale I)⁻¹ • Δ := by
  have hs := scale_ne I
  rw [project, hv, ← scale_sq, smul_smul, sq, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hs, mul_one]

omit [Nonempty I] in
private theorem pairing_project_right (v w : I → E) :
    pairing v (project w) =
      pairing v w - (Fintype.card I : ℝ)⁻¹ * ⟪∑ i, v i, ∑ i, w i⟫_ℝ := by
  simp only [pairing, project, inner_sub_right, sum_sub_distrib, real_inner_smul_right,
    ← mul_sum, ← sum_inner]

omit [Nonempty I] in
private theorem pairing_project_left (v w : I → E) :
    pairing (project v) w =
      pairing v w - (Fintype.card I : ℝ)⁻¹ * ⟪∑ i, v i, ∑ i, w i⟫_ℝ := by
  simp only [pairing, project, inner_sub_left, sum_sub_distrib, real_inner_smul_left,
    ← mul_sum, ← inner_sum]

/-- Two assignments with the same total displacement have this exact overlap. -/
theorem projected_overlap {v w : I → E} {Δ : E}
    (hv : ∑ b, v b = scale I • Δ) (hw : ∑ b, w b = scale I • Δ) :
    pairing (project v) (project w) = pairing v w - ‖Δ‖ ^ 2 := by
  have hs := scale_ne I
  rw [pairing_project_right, sum_project, inner_zero_left, mul_zero, sub_zero,
    pairing_project_left, hv, hw, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← scale_sq]
  field_simp

private theorem shifted_pairing {v : I → E} {Δ : E}
    (hv : ∑ b, v b = scale I • Δ) (θ : E) (Z : I → E) :
    pairing v (shifted θ Z) = pairing (project v) Z + ⟪Δ, θ⟫_ℝ := by
  have h : pairing v (shifted θ Z) =
      pairing v (project Z) + (scale I)⁻¹ * ⟪∑ i, v i, θ⟫_ℝ := by
    simp only [pairing, shifted, inner_add_right, sum_add_distrib, real_inner_smul_right,
      ← mul_sum, ← sum_inner]
  rw [h, pairing_project_right, pairing_project_left, hv, real_inner_smul_left Δ θ,
    inv_mul_cancel_left₀ (scale_ne I)]

/-- The layer tilt has a positive sign for the final layer norm squared. -/
theorem projected_likelihood {v : I → E} {θt θ₀ : E}
    (hv : ∑ b, v b = scale I • (θt - θ₀)) (Z : I → E) :
    likelihood v (shifted θt Z) =
      Real.exp ((‖θt‖ ^ 2 - ‖θ₀‖ ^ 2) / 2) * likelihood (project v) Z := by
  rw [likelihood, likelihood, ← Real.exp_add, shifted_pairing hv,
    projected_overlap hv hv, inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm θt θ₀]
  congr 1
  ring

/-- Any fixed mixture with the same displacement factors pointwise. -/
theorem averaged_likelihood {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (v : Ω → I → E) {θt θ₀ : E}
    (hv : ∀ a, ∑ b, v a b = scale I • (θt - θ₀)) (Z : I → E) :
    (∑ a, p a * likelihood (v a) (shifted θt Z)) =
      Real.exp ((‖θt‖ ^ 2 - ‖θ₀‖ ^ 2) / 2) * ∑ a, p a * likelihood (project (v a)) Z := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [projected_likelihood (hv a)]
  ring

end Centering

/-!
## A fixed packing on the second draw

Slots are indexed by S. For slot i the type M i indexes its moves. Empty slots
are allowed. G indexes allowed groups, D excluded groups, R blocks in a group.
The uniform sample space consists of one group injection and, independently,
one injection into R for each slot.
-/

abbrev Assignment (G R : Type*) {S : Type*} (M : S → Type*) :=
  (S ↪ G) × (∀ i, M i ↪ R)

abbrev Block (G D R : Type*) := (G × R) ⊕ (D × R)

variable {G D R S : Type*} {M : S → Type*}

/-- The group injection and the within-group injections together are injective. -/
def place (a : Assignment G R M) : (Σ i, M i) ↪ (G × R) where
  toFun m := (a.1 m.1, a.2 m.1 m.2)
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := a.1.injective (congrArg Prod.fst h)
    subst i'
    have hj : j = j' := (a.2 i).injective (congrArg Prod.snd h)
    subst j'
    rfl

private def relabel (M : S → Type*) (σ : Equiv.Perm G) (τ : Equiv.Perm R) :
    Equiv.Perm (Assignment G R M) :=
  Equiv.prodCongr (Equiv.embeddingCongr (Equiv.refl S) σ)
    (Equiv.piCongrRight fun i => Equiv.embeddingCongr (Equiv.refl (M i)) τ)

variable [Fintype S] [∀ i, Fintype (M i)] [DecidableEq G] [DecidableEq R]

/-- The raw block displacement on the available groups. -/
def load (w : (Σ i, M i) → E) (a : Assignment G R M) (b : G × R) : E :=
  ∑ m, if place a m = b then w m else 0

/-- Extend by zero to all blocks before projecting. -/
def raw (D : Type*) (w : (Σ i, M i) → E) (a : Assignment G R M) : Block G D R → E :=
  Sum.elim (load w a) (fun _ => 0)

omit [InnerProductSpace ℝ E] in
private theorem load_relabel (w : (Σ i, M i) → E) (a : Assignment G R M)
    (σ : Equiv.Perm G) (τ : Equiv.Perm R) (b : G × R) :
    load w (relabel M σ τ a) (Equiv.prodCongr σ τ b) = load w a b := by
  have hp (m) : place (relabel M σ τ a) m = Equiv.prodCongr σ τ (place a m) := rfl
  simp only [load, hp, Equiv.apply_eq_iff_eq]

omit [InnerProductSpace ℝ E] in
theorem norm_load_le (w : (Σ i, M i) → E) (a : Assignment G R M)
    {A : ℝ} (hA : 0 ≤ A) (hw : ∀ m, ‖w m‖ ≤ A) (b : G × R) :
    ‖load w a b‖ ≤ A := by
  by_cases h : ∃ m, place a m = b
  · obtain ⟨m, rfl⟩ := h
    unfold load
    rw [sum_eq_single m]
    · simpa using hw m
    · intro i _ hi
      simp [(place a).injective.ne hi]
    · simp
  · have h' : ∀ m, place a m ≠ b := fun m he => h ⟨m, he⟩
    simpa [load, h'] using hA

variable [Fintype G] [Fintype R]

omit [InnerProductSpace ℝ E] in
private theorem sum_load (w : (Σ i, M i) → E) (a : Assignment G R M) :
    ∑ b, load w a b = ∑ m, w m := by
  unfold load
  rw [sum_comm]
  simp

omit [InnerProductSpace ℝ E] in
theorem sum_raw (D : Type*) [Fintype D] (w : (Σ i, M i) → E) (a : Assignment G R M) :
    ∑ b, raw D w a b = ∑ m, w m := by
  rw [Fintype.sum_sum_type]
  simp [raw, sum_load]

section Uniform

variable [DecidableEq S]

omit [InnerProductSpace ℝ E] in
private theorem sum_load_same (w : (Σ i, M i) → E) (b c : G × R) :
    (∑ a : Assignment G R M, load w a b) = ∑ a : Assignment G R M, load w a c := by
  let σ := Equiv.swap b.1 c.1
  let τ := Equiv.swap b.2 c.2
  have hbc : Equiv.prodCongr σ τ b = c := by
    change (σ b.1, τ b.2) = c
    simp [σ, τ]
  rw [← Equiv.sum_comp (relabel M σ τ) (fun a => load w a c)]
  exact sum_congr rfl fun a _ => (hbc ▸ load_relabel w a σ τ b).symm

variable [Nonempty G] [Nonempty R] [Nonempty (Assignment G R M)]

/-- Exact mean of a single allowed block. Both levels of injections are averaged. -/
theorem injection_mean (w : (Σ i, M i) → E) (b : G × R) :
    (Fintype.card (Assignment G R M) : ℝ)⁻¹ • (∑ a : Assignment G R M, load w a b) =
      (Fintype.card (G × R) : ℝ)⁻¹ • ∑ m, w m := by
  have hb : (Fintype.card (G × R) : ℝ) ≠ 0 := by positivity
  have ha : (Fintype.card (Assignment G R M) : ℝ) ≠ 0 := by positivity
  rw [eq_inv_smul_iff₀ hb, smul_comm, inv_smul_eq_iff₀ ha]
  calc
    _ = ∑ _ : G × R, ∑ a : Assignment G R M, load w a b := by
      simp only [sum_const, card_univ, Nat.cast_smul_eq_nsmul]
    _ = ∑ c : G × R, ∑ a : Assignment G R M, load w a c :=
      sum_congr rfl fun c _ => sum_load_same w b c
    _ = _ := by
      rw [sum_comm]
      simp only [sum_load, sum_const, card_univ, Nat.cast_smul_eq_nsmul]


end Uniform

variable [Fintype D]

private theorem pairing_raw (v : Block G D R → E)
    (w : (Σ i, M i) → E) (a : Assignment G R M) :
    pairing v (raw D w a) = ∑ b, ⟪v (.inl b), load w a b⟫_ℝ := by
  rw [pairing, Fintype.sum_sum_type]
  simp [raw]

section Conditional

variable [DecidableEq S] [Nonempty G] [Nonempty R] [Nonempty (Assignment G R M)]

private theorem raw_mean (v : Block G D R → E) (w : (Σ i, M i) → E) :
    (Fintype.card (Assignment G R M) : ℝ)⁻¹ *
      (∑ a : Assignment G R M, pairing v (raw D w a)) =
    (Fintype.card (G × R) : ℝ)⁻¹ * ⟪∑ b, v (.inl b), ∑ m, w m⟫_ℝ := by
  simp_rw [pairing_raw]
  rw [sum_comm, mul_sum, sum_inner, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← inner_sum, ← real_inner_smul_right, injection_mean, real_inner_smul_right]

/-- Conditional on *any* supported first array v and the entire second packing w.
Here card G = B - d, card D = d and card R = r. No growth assumption is needed. -/
theorem conditional_overlap (v : Block G D R → E) (w : (Σ i, M i) → E) {Δ : E}
    (hex : ∀ b, v (.inr b) = 0)
    (hv : ∑ b, v b = scale (Block G D R) • Δ)
    (hw : ∑ m, w m = scale (Block G D R) • Δ) :
    (Fintype.card (Assignment G R M) : ℝ)⁻¹ *
      (∑ a : Assignment G R M, pairing (project v) (project (raw D w a))) =
      ‖Δ‖ ^ 2 * Fintype.card D / Fintype.card G := by
  have hv' : (∑ b, v (.inl b)) = scale (Block G D R) • Δ := by
    rw [Fintype.sum_sum_type] at hv
    simpa [hex] using hv
  have hproj (a : Assignment G R M) := projected_overlap hv ((sum_raw D w a).trans hw)
  have ha : (Fintype.card (Assignment G R M) : ℝ) ≠ 0 := by positivity
  simp_rw [hproj]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub, raw_mean,
    inv_mul_cancel_left₀ ha, hv', hw, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← mul_assoc (scale _) (scale _), ← sq, scale_sq]
  simp only [Block, Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

end Conditional


section Coupling

variable [DecidableEq S]

/-- Swap two possible next groups and exchange the two internal choices at
slot i. This is a permutation of the full assignment space. -/
def couple (i : S) (g g' : G) (u u' : M i ↪ R) : Equiv.Perm (Assignment G R M) :=
  Equiv.prodCongr (Equiv.embeddingCongr (Equiv.refl S) (Equiv.swap g g'))
    (Equiv.piCongrRight fun j =>
      if h : i = j then h ▸ Equiv.swap u u' else Equiv.refl _)

omit [Fintype S] [Fintype G] [Fintype R] in
private theorem couple_inside (i : S) (g g' : G) (u u' : M i ↪ R)
    (a : Assignment G R M) {j : S} (h : i ≠ j) :
    (couple i g g' u u' a).2 j = a.2 j := by
  simp [couple, h]

omit [Fintype S] [Fintype G] [Fintype R] in
/-- The prescribed next choice is changed and any earlier slots avoiding g'
are fixed. The latter is precisely the feasibility condition for g'. -/
theorem couple_next (a : Assignment G R M) (i : S) (g g' : G) (u u' : M i ↪ R)
    (hg : a.1 i = g) (hu : a.2 i = u) :
    let a' := couple i g g' u u' a
    a'.1 i = g' ∧ a'.2 i = u' ∧
      ∀ j, i ≠ j → a.1 j ≠ g' → a'.1 j = a.1 j ∧ a'.2 j = a.2 j := by
  refine ⟨?_, ?_, ?_⟩
  · change Equiv.swap g g' (a.1 i) = g'
    simp [hg]
  · simp [couple, hu]
  · intro j hij hj
    refine ⟨?_, couple_inside i g g' u u' a hij⟩
    change Equiv.swap g g' (a.1 j) = a.1 j
    apply Equiv.swap_apply_of_ne_of_ne _ hj
    exact fun h => hij (a.1.injective (hg.trans h.symm))

omit [Fintype G] [Fintype R] [InnerProductSpace ℝ E] in
private theorem load_fixed (w : (Σ i, M i) → E) (a : Assignment G R M)
    (i : S) (g g' : G) (u u' : M i ↪ R) (hg : a.1 i = g)
    {k : G} (hk : k ≠ g) (hk' : k ≠ g') (r : R) :
    load w (couple i g g' u u' a) (k, r) = load w a (k, r) := by
  let σ := Equiv.swap g g'
  have hσ : σ k = k := Equiv.swap_apply_of_ne_of_ne hk hk'
  have hσe (j) : σ (a.1 j) = k ↔ a.1 j = k := by
    calc
      _ ↔ σ (a.1 j) = σ k := by rw [hσ]
      _ ↔ _ := σ.injective.eq_iff
  unfold load
  refine sum_congr rfl ?_
  rintro ⟨j, m⟩ _
  change (if (σ (a.1 j), (couple i g g' u u' a).2 j m) = (k, r) then w ⟨j, m⟩ else 0) =
    (if (a.1 j, a.2 j m) = (k, r) then w ⟨j, m⟩ else 0)
  simp only [Prod.mk.injEq, hσe]
  by_cases h : i = j
  · subst j
    simp [hg, hk.symm]
  · rw [couple_inside i g g' u u' a h]

end Coupling

omit [DecidableEq R] in
private theorem two_group_bound (f : G × R → ℝ) (g g' : G) (A : ℝ)
    (hsupp : ∀ k, k ≠ g → k ≠ g' → ∀ r, f (k, r) = 0)
    (hf : ∀ b, |f b| ≤ 2 * A ^ 2) :
    |∑ b, f b| ≤ 4 * Fintype.card R * A ^ 2 := by
  let t : Finset G := {g, g'}
  have hcard : t.card ≤ 2 :=
    (card_insert_le _ _).trans_eq (by simp)
  have hc : (t.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have hs : ∑ k ∈ t, ∑ r, f (k, r) = ∑ k, ∑ r, f (k, r) := by
    refine sum_subset (subset_univ t) ?_
    intro k _ hk
    simp only [t, mem_insert, mem_singleton, not_or] at hk
    exact sum_eq_zero fun r _ => hsupp k hk.1 hk.2 r
  rw [Fintype.sum_prod_type, ← hs]
  calc
    _ ≤ ∑ k ∈ t, |∑ r, f (k, r)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ t, ∑ _r : R, 2 * A ^ 2 := by
      refine sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun r _ => hf (k, r)
    _ = (t.card : ℝ) * (Fintype.card R * (2 * A ^ 2)) := by simp [nsmul_eq_mul]
    _ ≤ 2 * (Fintype.card R * (2 * A ^ 2)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- A one-step coupling changes the projected overlap by at most 4 r A²,
including when the two internal injections differ. -/
theorem coupled_difference [DecidableEq S] [Nonempty G] [Nonempty R]
    (v : Block G D R → E) (w : (Σ i, M i) → E) {Δ : E}
    (hv : ∑ b, v b = scale (Block G D R) • Δ)
    (hw : ∑ m, w m = scale (Block G D R) • Δ)
    {A : ℝ} (hA : 0 ≤ A) (hV : ∀ b, ‖v (.inl b)‖ ≤ A) (hW : ∀ m, ‖w m‖ ≤ A)
    (a : Assignment G R M) (i : S) (g g' : G) (u u' : M i ↪ R) (hg : a.1 i = g) :
    |pairing (project v) (project (raw D w (couple i g g' u u' a))) -
      pairing (project v) (project (raw D w a))| ≤ 4 * Fintype.card R * A ^ 2 := by
  have hproj (c : Assignment G R M) := projected_overlap hv ((sum_raw D w c).trans hw)
  have hterm (c : Assignment G R M) (b : G × R) :
      |⟪v (.inl b), load w c b⟫_ℝ| ≤ A ^ 2 := by
    rw [sq]
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul (hV b) (norm_load_le w c hA hW b) (norm_nonneg _) hA)
  rw [hproj, hproj, sub_sub_sub_cancel_right, pairing_raw, pairing_raw, ← sum_sub_distrib]
  refine two_group_bound _ g g' A ?_ ?_
  · intro k hk hk' r
    rw [load_fixed w a i g g' u u' hg hk hk', sub_self]
  · intro b
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (hterm _ b) (hterm _ b))

#print axioms sum_project
#print axioms project_eq
#print axioms projected_overlap
#print axioms projected_likelihood
#print axioms averaged_likelihood
#print axioms norm_load_le
#print axioms sum_raw
#print axioms injection_mean
#print axioms conditional_overlap
#print axioms couple_next
#print axioms coupled_difference

end Dasef.Projection
