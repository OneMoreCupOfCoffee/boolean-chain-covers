import FibreRows
import RegionTail

/-! Conditional hash estimates averaged over the actual table distribution.
The loss on the complement of central tables is charged once. -/
noncomputable section
namespace Dasef.Fibre
open Finset Layers Words Real MarkerRate
open scoped Classical
variable {r : ℕ} {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
  (s : Option (Fin r) → ℕ) (ρ : ∀ j, Fin (s (some j)) → A)

def Central (C : ℝ) (T : Counts r) : Prop :=
  ∀ j, ∃ k : ℕ, count T j = k + 1 ∧ k < s (some j) ∧
    (s (some j) : ℝ) ≤ C * k ∧
    (s (some j) : ℝ) ≤ C * ↑(s (some j) - k : ℕ)

def loss (m : Letter r → ℕ) (C : ℝ) :=
  ∑ T ∈ tables s m, if Central s C T then 0 else weight m T

def err (M C δ U : ℝ) := 2 * M * exp (-(δ ^ 2 * U / (8 * (4 * (C + 1) + 3))))

def Balanced : Prop := ∀ j b,
  |((MarkerHash.positions (ρ j) b).card : ℝ) - (s (some j) : ℝ) / Fintype.card A| ≤ 1

theorem central_atom (T : Counts r) {C δ U : ℝ} (hC : 0 < C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsmall : δ * C ≤ 4) (hbig : 8 ≤ δ * U)
    (hU : ∀ j, C * (U * Fintype.card A) ≤ s (some j))
    (hbal : Balanced s ρ) (hT : Central s C T) (j : Fin r) (a : A) :
    let M : ℝ := Fintype.card A
    (1 - δ) / M - err M C δ U ≤ atom s ρ T j a ∧
      atom s ρ T j a ≤ (1 + δ) / M + err M C δ U := by
  intro M
  obtain ⟨k,hk,hkn,hl,hu⟩ := hT j
  let D : ℝ := ↑(s (some j) - k : ℕ) / M
  have hM : 0 < M := by unfold M; positivity
  have hd : U ≤ D := (le_div_iff₀ hM).mpr
    ((mul_le_mul_iff_right₀ hC).mp ((hU j).trans hu))
  have hb := hbig.trans (mul_le_mul_of_nonneg_left hd hδ.le)
  have hx := hash_central (ρ j) a hkn (show D = _ from rfl) hC.le hl hu hδ hδ1 hsmall hb (hbal j)
  have he : err M C δ D ≤ err M C δ U :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg δ))
      (by positivity)))) (by positivity)
  rw [atom, hk]
  exact ⟨(sub_le_sub_left he _).trans hx.1, hx.2.trans (add_le_add_right he _)⟩

set_option maxHeartbeats 600000 in
theorem row_bounds (m : Letter r → ℕ) (hm : ∑ c, m c = ∑ b, s b)
    {C δ U η : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsmall : δ * C ≤ 4)
    (hbig : 8 ≤ δ * U) (hU : ∀ j, C * (U * Fintype.card A) ≤ s (some j))
    (hbal : Balanced s ρ) (hbad : loss s m C ≤ η)
    (hd : δ + Fintype.card A * err (Fintype.card A) C δ U ≤ 1)
    (z : Fin r → A) :
    let M : ℝ := Fintype.card A
    let d := δ + M * err M C δ U
    let L : ℝ := Nat.multinomial univ m
    let N : ℝ := (MarkerTuple.slice (words (Sites s) m) (marker s ρ) z).card
    (1 - η) * (1 - d) ^ r * L / M ^ r ≤ N ∧
      N ≤ ((1 + d) ^ r + M ^ r * η) * L / M ^ r := by
  intro M d L N
  let X := ↥(tables s m)
  let p (T : X) := weight m T.val
  let J (T : X) (y : Fin r → A) := ((hits s ρ T.val y).card : ℝ) / L
  let good := univ.filter fun T : X => Central s C T.val
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.multinomial_pos univ m)
  have hM : 0 < M := by unfold M; positivity
  have hp (T : X) : 0 ≤ p T := by unfold p weight; positivity
  have ht : ∑ T, p T = 1 := by
    rw [← normalized s m hm]
    exact sum_coe_sort (tables s m) (weight m)
  have eq (T : X) : p T =
      ((univ.filter fun w : Word s => table s w = T.val).card : ℝ) / L := by
    rw [table_card s T.val ((mem_tables _ _ _).mp T.property).1, Nat.cast_prod]
    rfl
  have hj (T : X) (y : Fin r → A) : 0 ≤ J T y ∧ J T y ≤ p T := by
    rw [eq]
    unfold J hits
    constructor
    · positivity
    · apply div_le_div_of_nonneg_right _ hL.le
      exact Nat.cast_le.mpr (card_filter_le _ _)
  have hb : ∑ T ∈ univ \ good, p T ≤ η := by
    have he : univ \ good = univ.filter fun T : X => ¬ Central s C T.val := by
      ext T
      simp [good]
    rw [he, sum_filter]
    simp only [ite_not]
    exact (sum_coe_sort (tables s m) (fun T => if Central s C T then 0 else weight m T)).le.trans hbad
  have hc (T : X) (_ : T ∈ good) (y : Fin r → A) :
      J T y = p T * ∏ j, atom s ρ T.val j (y j) := by
    unfold J
    rw [hit_count, eq, div_mul_eq_mul_div]
  have h := MarkerTuple.tuple_bounds p good J (fun T => atom s ρ T.val) hp ht hj hb hδ.le
    (by unfold err; positivity : 0 ≤ err M C δ U) hd hc
    (fun T hT => central_atom s ρ T.val hC hδ hδ1 hsmall hbig hU hbal (mem_filter.mp hT).2) z
  have hn : ∑ T, J T z = N / L := by
    unfold J N
    rw [← sum_div, table_event]
    exact congrArg (fun x => x / L) (sum_coe_sort (tables s m) (fun T => ((hits s ρ T z).card : ℝ)))
  simp only [Fintype.card_fin, hn] at h
  rw [← mul_div_assoc, le_div_iff₀ hL, div_le_iff₀ hL] at h
  rw [div_le_iff₀ (pow_pos hM r), le_div_iff₀ (pow_pos hM r), mul_comm N]
  exact h

#print axioms central_atom
#print axioms row_bounds
end Dasef.Fibre
