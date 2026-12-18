import OuterTailBase

/-! If every letter count is at least the same lower threshold, the total
excess above it bounds the displacement of every partial sum. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Real
open scoped Classical
variable {r n : ℕ}

theorem cut_card (j : Fin r) : (Fibre.cut (some j)).card = j.val+1 := by
  have he : Fibre.cut (some j) = univ.filter (fun c : Letter r => c.val < j.val+1) := by
    ext c
    simp [Fibre.cut]
  rw [he,Fin.card_filter_val_lt,min_eq_right (by omega)]

private theorem residual (D : Finset (Letter r)) (a : Letter r → ℝ) (R N : ℝ)
    (ht : ∑ c, a c = N) (ha : ∀ c, (N-R)/((r:ℝ)+1) ≤ a c) :
    0 ≤ (∑ c ∈ D, a c) - (D.card : ℝ) * ((N-R)/((r:ℝ)+1)) ∧
    (∑ c ∈ D, a c) - (D.card : ℝ) * ((N-R)/((r:ℝ)+1)) ≤ R := by
  let b := (N-R)/((r:ℝ)+1)
  have h1 (U : Finset (Letter r)) :
      (∑ c ∈ U, (a c - b)) = (∑ c ∈ U, a c) - (U.card : ℝ)*b := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [← h1 D]
  constructor
  · exact sum_nonneg fun c _ => sub_nonneg.mpr (ha c)
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun c _ _ => sub_nonneg.mpr (ha c))) ?_
    rw [h1,ht,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)

theorem rank_control (x : Word n r) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, ((n:ℝ)-R)/((r:ℝ)+1) ≤ (Layers.tally x i : ℝ)) (j : Fin r) :
    |(Fibre.initial (Layers.tally x) j : ℝ) - ((j.val+1:ℝ)*((n:ℝ)/(r+1)))| ≤ R := by
  let D := Fibre.cut (some j)
  have ht : ∑ c, (Layers.tally x c : ℝ) = n := by
    rw [← Nat.cast_sum, Layers.tally_total, Fintype.card_fin]
  have hu : (∑ _ : Letter r, (n:ℝ) / ((r:ℝ)+1)) = n := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      mul_div_cancel₀ _ (by positivity)]
  have ha := residual D (fun c => (Layers.tally x c : ℝ)) R n ht h
  have hb := residual D (fun _ => (n:ℝ)/((r:ℝ)+1)) R n hu
    (fun _ => div_le_div_of_nonneg_right (sub_le_self _ hR) (by positivity))
  rw [sum_const,nsmul_eq_mul] at hb
  have hc : (D.card:ℝ) = (j.val:ℝ)+1 := by rw [show D.card = _ from cut_card j]; simp
  rw [Fibre.initial,Nat.cast_sum,← hc,abs_le]
  change -R ≤ (∑ c ∈ D, (Layers.tally x c : ℝ)) - D.card*((n:ℝ)/(r+1)) ∧ _
  constructor <;> linarith

#print axioms cut_card
#print axioms rank_control
end Dasef.Outer
