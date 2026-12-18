import Gaussian

/-! A finite alternative to the multivariate central limit passage in Appendix C.
H is the negative log mass, including the normalizer for the margins.
Moving by a sum of shifts changes those margins as well as block counts.
-/
namespace Dasef.Transport
open Finset Real Gaussian
open scoped RealInnerProductSpace
noncomputable section

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup X] [DecidableEq ι]

def change (H : X → ℝ) (x b : X) : ℝ := H (x+b) - H x

/-- A local hypothesis at all corners of the cube of partial shifts. -/
def Mixed (H : X → ℝ) (x : X) (d : ι → X) (v : ι → E) (T : Finset ι) (δ : ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ U ⊆ T, i ∉ U → j ∉ U →
    |change H ((x + ∑ k ∈ U, d k) + d j) (d i) -
     change H (x + ∑ k ∈ U, d k) (d i) - ⟪v i, v j⟫| ≤ δ

theorem telescope {H : X → ℝ} {x : X} {d : ι → X} {v : ι → E} {T : Finset ι}
    {δ : ℝ} (hm : Mixed H x d v T δ) {i : ι} (hi : i ∈ T)
    (U : Finset ι) (hu : U ⊆ T) (hiu : i ∉ U) :
    |change H (x + ∑ k ∈ U, d k) (d i) - change H x (d i) -
      ⟪v i, ∑ k ∈ U, v k⟫| ≤ U.card * δ := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert j U hj ih =>
    obtain ⟨hjT,hU⟩ := insert_subset_iff.mp hu
    have hij : i ≠ j := fun e => hiu (mem_insert.mpr (Or.inl e))
    have hiU : i ∉ U := fun hu => hiu (mem_insert.mpr (Or.inr hu))
    have h := hm i hi j hjT hij U hU hiU hj
    rw [sum_insert hj, sum_insert hj, inner_add_right, card_insert_of_notMem hj, Nat.cast_add,
      Nat.cast_one, ← add_assoc, add_right_comm x (d j)]
    obtain ⟨hl,hr⟩ := abs_le.mp h
    obtain ⟨hl',hr'⟩ := abs_le.mp (ih hU hiU)
    apply abs_le.mpr
    constructor <;> linarith

def defect (H : X → ℝ) (x : X) (d : ι → X) (v : ι → E) (T : Finset ι) : ℝ :=
  change H x (∑ i ∈ T, d i) - (∑ i ∈ T, change H x (d i)) - cross v T

theorem defect_bound {H : X → ℝ} {x : X} {d : ι → X} {v : ι → E} {T : Finset ι}
    {δ : ℝ} (hδ : 0 ≤ δ) (hm : Mixed H x d v T δ) :
    |defect H x d v T| ≤ (T.card : ℝ)^2 * δ := by
  induction T using Finset.induction_on with
  | empty => simp [defect, change, cross]
  | @insert i T hi ih =>
    have hsub := subset_insert i T
    have h := telescope hm (mem_insert_self i T) T hsub hi
    have h0 := ih (fun j hj k hk hjk U hU => hm j (hsub hj) k (hsub hk) hjk U (hU.trans hsub))
    have heq : defect H x d v (insert i T) =
        (change H (x + ∑ j ∈ T, d j) (d i) - change H x (d i) -
          ⟪v i, ∑ j ∈ T, v j⟫) + defect H x d v T := by
      simp only [defect, change, cross, sum_insert hi, norm_add_sq_real]
      rw [← add_assoc x (d i), add_right_comm x (d i)]
      ring
    rw [heq, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply (abs_add_le _ _).trans
    apply (add_le_add h h0).trans
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) hδ]

def ratio (H : X → ℝ) (x b : X) : ℝ := exp (-change H x b)

omit [InnerProductSpace ℝ E] [DecidableEq ι] in
theorem transport (H : X → ℝ) (x : X) (d : ι → X) (v : ι → E) (T : Finset ι) :
    exp (-H x) * (∏ i ∈ T, ratio H x (d i)) =
      exp (-H (x + ∑ i ∈ T, d i)) * exp (cross v T) * exp (defect H x d v T) := by
  simp only [ratio, ← exp_sum, sum_neg_distrib, ← exp_add, defect, change]
  congr 1
  ring

omit [InnerProductSpace ℝ E] [DecidableEq ι] in
/-- Compare a product moment on a good set to a scalar. Outside that set
no estimate on the likelihood ratios is needed. -/
theorem transferred {H : X → ℝ} {d : ι → X} {v : ι → E} (T : Finset ι)
    (good : Finset X) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hlo : 1 - η ≤ ∑ x ∈ good, exp (-H (x + ∑ i ∈ T, d i)))
    (hhi : (∑ x ∈ good, exp (-H (x + ∑ i ∈ T, d i))) ≤ 1)
    (hdef : ∀ x ∈ good, |defect H x d v T| ≤ ε) :
    |(∑ x ∈ good, exp (-H x) * ∏ i ∈ T, ratio H x (d i)) - exp (cross v T)| ≤
      exp (cross v T) * (η + (exp ε - 1)) := by
  let s := fun x => exp (-H (x + ∑ i ∈ T, d i))
  let b := exp (cross v T)
  let F := fun x => exp (defect H x d v T)
  have hb : 0 ≤ b := (exp_pos _).le
  have hs x : 0 ≤ s x := (exp_pos _).le
  have hsum : |(∑ x ∈ good, s x * F x) - 1| ≤ η + (exp ε - 1) := by
    apply abs_le.mpr
    constructor
    · have hl : (1 - η) * exp (-ε) ≤ ∑ x ∈ good, s x * F x := by
        apply (mul_le_mul_of_nonneg_right hlo (exp_pos (-ε)).le).trans
        rw [sum_mul]
        exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (abs_le.mp (hdef x hx)).1) (hs x)
      have hsym := Real.add_one_le_exp (-ε)
      have hh := Real.add_one_le_exp ε
      have hu := exp_le_one_iff.mpr (neg_nonpos.mpr hε)
      nlinarith [mul_le_mul_of_nonneg_left hu hη]
    · have hh : (∑ x ∈ good, s x * F x) ≤ 1 * exp ε := by
        apply le_trans _ (mul_le_mul_of_nonneg_right hhi (exp_pos ε).le)
        rw [sum_mul]
        exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (abs_le.mp (hdef x hx)).2) (hs x)
      linarith
  have eq : (∑ x ∈ good, exp (-H x) * ∏ i ∈ T, ratio H x (d i)) - exp (cross v T) =
      b * ((∑ x ∈ good, s x * F x) - 1) := by
    rw [mul_sub, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [transport H x d v T]
    change s x * b * F x = b * (s x * F x)
    ring
  rw [eq, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left hsum hb

#print axioms telescope
#print axioms defect_bound
#print axioms transport
#print axioms transferred
end
end Dasef.Transport
