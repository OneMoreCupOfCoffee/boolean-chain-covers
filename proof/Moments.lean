import Graph
import Edge
import Gaussian

/-! Appendix C. A quantitative lower tail for a finite mixture of normal shifts.
The only overlap input is a pair of scalar exponential tests, conditional on one draw.
-/
noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Dasef.Moments
open Dasef.Gaussian
variable {E Ω S ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype S] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}

theorem centered (hX : NormalProjections X μ) (p : S → ℝ) (hp : ∑ a, p a = 1)
    (v : S → E) (V : Finset ι) :
    Integrable (fun ω => (mixture p v (X ω) - 1) ^ V.card) μ ∧
    (∫ ω, (mixture p v (X ω) - 1) ^ V.card ∂μ) =
      ∑ G ∈ Graph.covering V, ∑ a : ι → S, mass p a *
        ∏ e ∈ G, (Real.exp (cross (v ∘ a) e) - 1) := by
  classical
  simp_rw [Graph.centered_pow V]
  have H : ∀ T ∈ V.powerset, Integrable (fun ω =>
      (-1 : ℝ) ^ (V.card - T.card) * mixture p v (X ω) ^ T.card) μ :=
    fun T _ => (raw hX p hp v T).1.const_mul _
  refine ⟨integrable_finsetSum _ H, ?_⟩
  rw [integral_finsetSum _ H, ← Graph.mixture]
  refine sum_congr rfl ?_
  intro T _
  rw [integral_const_mul, (raw hX p hp v T).2]

/-- The expectation is over the second draw only. -/
def Test (p : S → ℝ) (v : S → E) (k : ℕ) (r C : ℝ) : Prop :=
  ∀ x, (∑ y, p y * (Real.exp (k * (⟪v x,v y⟫ / r)) +
    Real.exp (k * (-⟪v x,v y⟫ / r)))) ≤ C

theorem edge_moment {p : S → ℝ} (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a)
    {v : S → E} {k : ℕ} {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : Test p v k r C) {e : Finset ι} (he : e.card = 2) :
    ∑ a : ι → S, mass p a * |Real.exp (cross (v ∘ a) e) - 1| ^ k ≤ r ^ k * C := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp he
  simp only [cross_pair _ hij, Function.comp_apply, mass]
  rw [Graph.edge_marginal hij p hp (fun x y => |Real.exp ⟪v x,v y⟫ - 1| ^ k)]
  calc
    _ ≤ ∑ x, p x * (r ^ k * C) := by
        refine sum_le_sum fun x _ => ?_
        simp only [mul_assoc (p x), ← mul_sum]
        exact mul_le_mul_of_nonneg_left (Edge.weighted p (fun y => ⟪v x,v y⟫)
          univ (fun i _ => hp0 i) hr hr1 k (ht x)) (hp0 x)
    _ = _ := by rw [← sum_mul, hp, one_mul]

def cost (V : Finset ι) : ℝ := ∑ G ∈ Graph.covering V, (G.card : ℝ)

theorem moment_bound (hX : NormalProjections X μ) {p : S → ℝ}
    (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a) {v : S → E} (V : Finset ι)
    {m : ℕ} (hm : 0 < m) (hV : V.card = 2 * m)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (ht : ∀ k, m ≤ k → k ≤ (V.powersetCard 2).card → Test p v k r C) :
    (∫ ω, (mixture p v (X ω) - 1) ^ (2*m) ∂μ) ≤ cost V * (r ^ m * C) := by
  classical
  rw [← hV, (centered hX p hp v V).2, cost, sum_mul]
  refine sum_le_sum ?_
  intro G hG
  have hs : G ⊆ V.powersetCard 2 := mem_powerset.mp (mem_filter.mp hG).1
  have hsize : m ≤ G.card := by have := Graph.edge_bound hG; omega
  have hne := card_pos.mp (hm.trans_le hsize)
  have hp' : ∀ a : ι → S, a ∈ univ → 0 ≤ mass p a :=
    fun a _ => prod_nonneg (fun i _ => hp0 (a i))
  apply Edge.graph_bound G hne univ (mass p) hp' (fun a e => Real.exp (cross (v ∘ a) e) - 1)
    hr.le hr1 hC hsize
  intro e he
  exact edge_moment hp hp0 hr hr1 (ht G.card hsize (card_le_card hs))
    (mem_powersetCard.mp (hs he)).2

/-- The closed lower tail. In particular the estimate includes all atoms on the boundary. -/
theorem lower_tail (hX : NormalProjections X μ) {p : S → ℝ}
    (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a) {v : S → E} (V : Finset ι)
    {m : ℕ} (hm : 0 < m) (hV : V.card = 2 * m)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (ht : ∀ k, m ≤ k → k ≤ (V.powersetCard 2).card → Test p v k r C)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | mixture p v (X ω) ≤ 1 - ε} ≤
      cost V * (r ^ m * C) / ε ^ (2*m) := by
  let Y := fun ω => mixture p v (X ω)
  let F := fun ω => (Y ω - 1) ^ (2*m)
  have ev : Even (2*m) := even_two_mul _
  have hint : Integrable F μ := by
    have h := (centered hX p hp v V).1
    rw [hV] at h
    exact h
  have sub : {ω | mixture p v (X ω) ≤ 1 - ε} ⊆ {ω | ε ^ (2*m) ≤ F ω} := by
    intro ω hw
    change Y ω ≤ 1 - ε at hw
    change ε ^ (2*m) ≤ (Y ω - 1) ^ (2*m)
    rw [← ev.pow_abs (Y ω - 1)]
    apply pow_le_pow_left₀ hε.le
    exact (show ε ≤ -(Y ω - 1) by linarith).trans (neg_le_abs _)
  have hf : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun ω => ev.pow_nonneg (Y ω - 1)
  rw [le_div_iff₀ (pow_pos hε _), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (pow_nonneg hε.le _)).trans
    ((mul_meas_ge_le_integral_of_nonneg hf hint _).trans
      (moment_bound hX hp hp0 V hm hV hr hr1 hC ht))

#print axioms centered
#print axioms edge_moment
#print axioms moment_bound
#print axioms lower_tail
end Dasef.Moments
