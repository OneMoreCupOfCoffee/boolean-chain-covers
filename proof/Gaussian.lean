import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Appendix C. Gaussian exponential products and independent finite replicas.
The Gaussian hypothesis is on scalar projections of one random vector.
No independence of the different projections is assumed.
-/
noncomputable section
namespace Dasef.Gaussian
open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal
variable {E ι Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq ι] [MeasurableSpace Ω]

def cross (v : ι → E) (T : Finset ι) : ℝ :=
  (‖∑ i ∈ T, v i‖ ^ 2 - ∑ i ∈ T, ‖v i‖ ^ 2) / 2

theorem cross_pair (v : ι → E) {i j : ι} (h : i ≠ j) :
    cross v {i,j} = ⟪v i, v j⟫ := by
  simp [cross, h, norm_add_sq_real]

theorem cross_sum (v : ι → E) (T : Finset ι) :
    cross v T = ∑ e ∈ T.powersetCard 2, cross v e := by
  induction T using Finset.induction_on with
  | empty =>
    rw [powersetCard_eq_empty.mpr (by simp)]
    simp [cross]
  | @insert i T hi ih =>
    have dis : Disjoint (T.powersetCard 2) ((T.powersetCard 1).image (insert i)) := by
      refine Finset.disjoint_left.mpr ?_
      intro u hu hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact hi ((mem_powersetCard.mp hu).1 (mem_insert_self i x))
    have inj : Set.InjOn (insert i) (↑(T.powersetCard 1) : Set (Finset ι)) := by
      intro x hx y hy h
      have xi : i ∉ x := fun h' => hi ((mem_powersetCard.mp hx).1 h')
      have yi : i ∉ y := fun h' => hi ((mem_powersetCard.mp hy).1 h')
      simpa [xi, yi] using congrArg (fun z : Finset ι => z.erase i) h
    rw [powersetCard_succ_insert hi 1, sum_union dis, ← ih, sum_image inj,
      powersetCard_one, sum_map]
    have aux : (∑ j ∈ T, cross v (insert i {j})) =
        ∑ j ∈ T, ⟪v i, v j⟫ := by
      refine sum_congr rfl ?_
      intro j hj
      exact cross_pair v (by rintro rfl; exact hi hj)
    change cross v (insert i T) = cross v T + ∑ j ∈ T, cross v (insert i {j})
    rw [aux, ← inner_sum]
    simp only [cross, sum_insert hi, norm_add_sq_real]
    ring

def shift (u z : E) : ℝ := Real.exp (⟪u,z⟫ - ‖u‖ ^ 2 / 2)

def NormalProjections (X : Ω → E) (μ : Measure Ω) : Prop :=
  ∀ u : E, HasLaw (fun ω => ⟪u, X ω⟫)
    (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}

omit [DecidableEq ι] in
theorem shift_product (v : ι → E) (T : Finset ι) (z : E) :
    (∏ i ∈ T, shift (v i) z) =
    Real.exp ⟪∑ i ∈ T, v i, z⟫ * Real.exp (-(∑ i ∈ T, ‖v i‖ ^ 2) / 2) := by
  simp only [shift, ← Real.exp_sum, ← Real.exp_add, sum_sub_distrib, sum_inner,
    ← Finset.sum_div]
  congr 1
  ring

theorem joint (hX : NormalProjections X μ) (v : ι → E) (T : Finset ι) :
    Integrable (fun ω => ∏ i ∈ T, shift (v i) (X ω)) μ ∧
    (∫ ω, ∏ i ∈ T, shift (v i) (X ω) ∂μ) =
       ∏ e ∈ T.powersetCard 2, Real.exp (cross v e) := by
  let u := ∑ i ∈ T, v i
  have hm := mgf_gaussianReal (hX u) 1
  have hpos : 0 < mgf (fun ω => ⟪u, X ω⟫) μ 1 := by rw [hm]; exact Real.exp_pos _
  have hi := mgf_pos_iff.mp hpos
  simp only [mgf, one_mul, zero_add, one_pow, mul_one] at hm hi
  simp only [shift_product]
  refine ⟨hi.mul_const _, ?_⟩
  rw [integral_mul_const, hm, ← Real.exp_sum, ← cross_sum, ← Real.exp_add]
  unfold cross
  change Real.exp (‖∑ i ∈ T, v i‖ ^ 2 / 2 + -(∑ i ∈ T, ‖v i‖ ^ 2) / 2) = _
  congr 1
  ring

variable [Fintype ι] [Fintype S]

def mixture (p : S → ℝ) (v : S → E) (z : E) : ℝ :=
  ∑ a, p a * shift (v a) z

def mass (p : S → ℝ) (a : ι → S) : ℝ := ∏ i, p (a i)

theorem replica (p : S → ℝ) (hp : ∑ a, p a = 1) (v : S → E) (z : E)
    (T : Finset ι) :
    mixture p v z ^ T.card =
      ∑ a : ι → S, mass p a * ∏ i ∈ T, shift (v (a i)) z := by
  classical
  let g : ι → S → ℝ := fun i x => p x * if i ∈ T then shift (v x) z else 1
  calc
    _ = ∏ i : ι, ∑ x : S, g i x := by
        have eq : ∀ i, (∑ x : S, g i x) = if i ∈ T then mixture p v z else 1 := by
          intro i
          by_cases h : i ∈ T <;> simp [g, h, mixture, hp]
        simp_rw [eq]
        rw [← prod_filter]
        simp
    _ = _ := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl ?_
        intro a _
        simp only [g, prod_mul_distrib, mass]
        rw [← prod_filter]
        simp

theorem raw (hX : NormalProjections X μ) (p : S → ℝ) (hp : ∑ a, p a = 1)
    (v : S → E) (T : Finset ι) :
    Integrable (fun ω => mixture p v (X ω) ^ T.card) μ ∧
    (∫ ω, mixture p v (X ω) ^ T.card ∂μ) =
      ∑ a : ι → S, mass p a * ∏ e ∈ T.powersetCard 2, Real.exp (cross (v ∘ a) e) := by
  classical
  simp_rw [replica p hp v _ T]
  have H : ∀ a : ι → S, Integrable
      (fun ω => mass p a * ∏ i ∈ T, shift (v (a i)) (X ω)) μ :=
    fun a => (joint hX (v ∘ a) T).1.const_mul _
  refine ⟨integrable_finsetSum _ (fun a _ => H a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => H a)]
  refine sum_congr rfl ?_
  intro a _
  rw [integral_const_mul, ← (joint hX (v ∘ a) T).2]
  rfl

#print axioms cross_pair
#print axioms cross_sum
#print axioms shift_product
#print axioms joint
#print axioms replica
#print axioms raw
end Dasef.Gaussian
