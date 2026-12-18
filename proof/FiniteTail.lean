import Moments
import Transport

/-! A finite version of the graph argument. The variable x is a count table.
The good set is never normalized again after truncation. -/
noncomputable section
open Finset Real
namespace Dasef.FiniteTail
open Gaussian Transport Moments
variable {S ι E X : Type*} [Fintype S] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mass_total (p : S → ℝ) (hp : ∑ s, p s = 1) :
    (∑ a : ι → S, mass p a) = 1 := by
  classical
  rw [show (∑ a : ι → S, mass p a) = ∏ _ : ι, ∑ x : S, p x from
    (Fintype.prod_sum (fun _ : ι => fun x : S => p x)).symm]
  simp [hp]

theorem replicate (p : S → ℝ) (hp : ∑ a, p a = 1) (f : S → ℝ) (T : Finset ι) :
    (∑ x, p x * f x) ^ T.card =
      ∑ a : ι → S, mass p a * ∏ i ∈ T, f (a i) := by
  classical
  let g : ι → S → ℝ := fun i x => p x * if i ∈ T then f x else 1
  calc
    _ = ∏ i : ι, ∑ x : S, g i x := by
        have eq : ∀ i, (∑ x : S, g i x) = if i ∈ T then ∑ x, p x * f x else 1 := by
          intro i
          by_cases h : i ∈ T <;> simp [g, h, hp]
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

def ideal (p : S → ℝ) (v : S → E) (T : Finset ι) : ℝ :=
  ∑ a : ι → S, mass p a * ∏ e ∈ T.powersetCard 2, exp (cross (v ∘ a) e)

theorem compare {p : S → ℝ} (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a)
    (v : S → E) (T : Finset ι) (L : Finset X) (q : X → ℝ) (f : X → S → ℝ)
    {err : ℝ}
    (h : ∀ a : ι → S, |(∑ x ∈ L, q x * ∏ i ∈ T, f x (a i)) -
      exp (cross (v ∘ a) T)| ≤ err) :
    |(∑ x ∈ L, q x * (∑ s, p s * f x s) ^ T.card) - ideal p v T| ≤ err := by
  classical
  simp_rw [replicate p hp (f _) T, mul_sum]
  rw [sum_comm, ideal, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hnorm : (∑ a : ι → S, mass p a * err) = err := by
    rw [← sum_mul, mass_total p hp, one_mul]
  apply le_trans _ hnorm.le
  refine sum_le_sum ?_
  intro a _
  have ha : 0 ≤ mass p a := prod_nonneg fun i _ => hp0 _
  simp_rw [mul_left_comm (q _) (mass p a), ← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg ha,
    ← exp_sum, ← cross_sum]
  exact mul_le_mul_of_nonneg_left (h a) ha

omit [InnerProductSpace ℝ E] in
theorem centered_error (p : S → ℝ) (v : S → E) (V : Finset ι) (L : Finset X)
    (q Y : X → ℝ) {err : ℝ}
    (h : ∀ T ⊆ V, |(∑ x ∈ L, q x * Y x ^ T.card) - ideal p v T| ≤ err) :
    (∑ x ∈ L, q x * (Y x - 1) ^ V.card) ≤
      (∑ G ∈ Graph.covering V, ∑ a : ι → S, mass p a *
         ∏ e ∈ G, (exp (cross (v ∘ a) e) - 1)) + 2 ^ V.card * err := by
  classical
  rw [← Graph.mixture]
  simp only [Graph.centered_pow V, mul_sum V.powerset]
  rw [sum_comm]
  have count : (2 : ℝ)^V.card * err = ∑ _T ∈ V.powerset, err := by
    simp [nsmul_eq_mul]
  rw [count, ← sum_add_distrib]
  refine sum_le_sum fun T hT => ?_
  let s : ℝ := (-1 : ℝ)^(V.card - T.card)
  change (∑ x ∈ L, q x * (s * Y x ^ T.card)) ≤ s * ideal p v T + err
  simp_rw [mul_left_comm (q _) s, ← mul_sum]
  rw [← sub_le_iff_le_add', ← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul, show |s| = 1 by simp [s, abs_pow], one_mul]
  exact h T (mem_powerset.mp hT)

theorem lower {p : S → ℝ} (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a)
    {v : S → E} (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2*m)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (ht : ∀ k, m ≤ k → k ≤ (V.powersetCard 2).card → Test p v k r C)
    (L : Finset X) (q Y : X → ℝ) (hq : ∀ x ∈ L, 0 ≤ q x)
    {err ε : ℝ} (hε : 0 < ε)
    (h : ∀ T ⊆ V, |(∑ x ∈ L, q x * Y x ^ T.card) - ideal p v T| ≤ err) :
    (∑ x ∈ L, if Y x ≤ 1 - ε then q x else 0) ≤
      (cost V * (r ^ m * C) + 2 ^ V.card * err) / ε ^ (2*m) := by
  classical
  rw [le_div_iff₀ (pow_pos hε _), sum_mul]
  apply le_trans _ ((centered_error p v V L q Y h).trans (add_le_add_left _ _))
  · refine sum_le_sum ?_
    intro x hx
    rw [hV]
    have ev : Even (2*m) := even_two_mul _
    split
    next hbad =>
      apply mul_le_mul_of_nonneg_left _ (hq x hx)
      rw [← ev.pow_abs (Y x - 1)]
      exact pow_le_pow_left₀ hε.le ((show ε ≤ -(Y x - 1) by linarith).trans (neg_le_abs _)) _
    next => rw [zero_mul]; exact mul_nonneg (hq x hx) (ev.pow_nonneg _)
  · rw [cost, sum_mul]
    refine sum_le_sum ?_
    intro G hG
    have hs : G ⊆ V.powersetCard 2 := mem_powerset.mp (mem_filter.mp hG).1
    have hsize : m ≤ G.card := by have := Graph.edge_bound hG; omega
    have hne := card_pos.mp (hm.trans_le hsize)
    have hp' : ∀ a : ι → S, a ∈ univ → 0 ≤ mass p a :=
      fun a _ => prod_nonneg (fun i _ => hp0 _)
    apply Edge.graph_bound G hne univ (mass p) hp' (fun a e => exp (cross (v ∘ a) e) - 1)
      hr.le hr1 hC hsize
    intro e he
    exact edge_moment hp hp0 hr hr1 (ht G.card hsize (card_le_card hs))
      (mem_powersetCard.mp (hs he)).2

variable [AddCommGroup X]

/-- Truncated finite likelihood, with the error explicitly paid for.
The coefficient H includes the normalizing factorials of the margins. -/
theorem table_bound {p : S → ℝ} (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a)
    {v : S → E} (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2*m)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (ht : ∀ k, m ≤ k → k ≤ (V.powersetCard 2).card → Test p v k r C)
    (L : Finset X) (H : X → ℝ) (d : S → X)
    {δ η B ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hε : 0 < ε)
    (hmax : ∀ T ⊆ V, ∀ a : ι → S, exp (cross (v ∘ a) T) ≤ B)
    (hshift : ∀ T ⊆ V, ∀ a : ι → S,
      (∑ x ∈ L, exp (-H (x + ∑ i ∈ T, d (a i)))) ∈ Set.Icc (1-η) 1)
    (hmix : ∀ T ⊆ V, ∀ a : ι → S, ∀ x ∈ L, Mixed H x (d ∘ a) (v ∘ a) T δ) :
    (∑ x ∈ L, if (∑ s, p s * ratio H x (d s)) ≤ 1 - ε then exp (-H x) else 0) ≤
      (cost V * (r ^ m * C) + 2 ^ V.card *
         (B * (η + (exp ((V.card : ℝ)^2 * δ) - 1)))) / ε ^ (2*m) := by
  apply lower hp hp0 V hm hV hr hr1 hC ht L (fun x => exp (-H x))
    (fun x => ∑ s, p s * ratio H x (d s)) (fun _ _ => (exp_pos _).le) hε
  intro T hT
  apply compare hp hp0 v T L _ (fun x s => ratio H x (d s))
  intro a
  have hD : 0 ≤ (V.card : ℝ)^2 * δ := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (hmax T hT a)
    (add_nonneg hη (sub_nonneg.mpr (one_le_exp_iff.mpr hD))))
  refine transferred (H := H) (d := d ∘ a) T L hη hD (hshift T hT a).1 (hshift T hT a).2 ?_
  intro x hx
  have hle : (T.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hT
  exact (defect_bound hδ (hmix T hT a x hx)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) hδ)

#print axioms mass_total
#print axioms replicate
#print axioms compare
#print axioms centered_error
#print axioms lower
#print axioms table_bound
end Dasef.FiniteTail
