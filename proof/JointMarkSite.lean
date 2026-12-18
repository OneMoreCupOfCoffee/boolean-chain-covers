import JointMarkSwap

/-! One-residue co-occurrence bound. The denominator is the number of
unchanged sites at the first checkpoint. Only the additional steps between
checkpoints can cover any particular one of those sites. -/
noncomputable section
namespace Dasef.JointMark
open Finset
variable {f : ℕ}

def marginal (X A : Finset (Fin f)) (u v : ℕ) : ℝ :=
  ∑ π : Order f, if X.card + (u + v) ≤ f ∧ state X π u = A then weight π else 0

theorem marginal_nonneg (X A : Finset (Fin f)) (u v : ℕ) : 0 ≤ marginal X A u v := by
  refine sum_nonneg fun π _ => ?_
  split
  · exact weight_nonneg π
  · exact le_rfl

theorem site_eq (X A : Finset (Fin f)) (u v w : ℕ) (a : Fin f)
    (hx : X ⊆ A) (ha : a ∉ A) (huw : u ≤ w) (hw : X.card + w ≤ f) :
    site X A u v w a = ((w-u : ℕ) : ℝ) / ((f-A.card : ℕ) : ℝ) * marginal X A u v := by
  have hd : (univ \ A).card = f - A.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hc : (f - A.card : ℕ) ≠ 0 := by
    rw [← hd]
    exact (card_pos.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩).ne'
  have hh : (∑ b ∈ univ \ A, site X A u v w b) =
      ((f-A.card : ℕ) : ℝ) * site X A u v w a := by
    rw [sum_congr rfl (fun b hb => exchange X A u v w b a hx (mem_sdiff.mp hb).2 ha),
      sum_const,nsmul_eq_mul,hd]
  rw [div_mul_eq_mul_div,eq_div_iff (Nat.cast_ne_zero.mpr hc),mul_comm,← hh]
  unfold site marginal
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : X.card + (u + v) ≤ f ∧ state X π u = A
  · have hs := mono X π huw
    rw [h.2] at hs
    have hf : (univ \ A).filter (fun j => j ∈ state X π w) = state X π w \ A := by
      ext j
      simp [and_comm]
    have hA := card X π u
    rw [h.2] at hA
    have hdiff : (state X π w).card - A.card = w - u := by
      rw [card]
      omega
    simp only [h,true_and,↓reduceIte]
    rw [← sum_filter,hf,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hdiff]
  · simp [h]

def joint (X A B : Finset (Fin f)) (u v w t : ℕ) : ℝ :=
  ∑ π : Order f, if (X.card + (u+v) ≤ f ∧ state X π u = A) ∧
    (X.card + (w+t) ≤ f ∧ state X π w = B) then weight π else 0

theorem joint_nonneg (X A B : Finset (Fin f)) (u v w t : ℕ) :
    0 ≤ joint X A B u v w t := by
  refine sum_nonneg fun π _ => ?_
  split
  · exact weight_nonneg π
  · exact le_rfl

theorem joint_marginal (X A B : Finset (Fin f)) (u v w t : ℕ) :
    joint X A B u v w t ≤ marginal X A u v := by
  refine sum_le_sum fun π _ => ?_
  by_cases hu : X.card + (u+v) ≤ f ∧ state X π u = A
  · simp only [hu,true_and,↓reduceIte]
    split
    · exact le_rfl
    · exact weight_nonneg π
  · simp [hu]

/-- This bound also covers impossible first or second hits and the case of
a zero denominator, since a strict increase must then fail. -/
theorem joint_le (X A B : Finset (Fin f)) (u v w t : ℕ) (hu : u < w) :
    joint X A B u v w t ≤
      ((w - u : ℕ) : ℝ) / ((f - A.card : ℕ) : ℝ) * marginal X A u v := by
  by_cases h : ∃ π : Order f, (X.card + (u+v) ≤ f ∧ state X π u = A) ∧
      (X.card + (w+t) ≤ f ∧ state X π w = B)
  · obtain ⟨π,⟨_,hA⟩,hw,hB⟩ := h
    have hx := mono X π (Nat.zero_le u)
    rw [start,hA] at hx
    have hc : A.card < B.card := by
      rw [← hA,← hB,card,card]
      omega
    obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hc
    rw [← site_eq X A u v w a hx hn hu.le (by omega)]
    refine sum_le_sum fun τ _ => ?_
    split
    next hτ =>
      rw [ite_eq_left (show (X.card + (u + v) ≤ f ∧ state X τ u = A) ∧
        a ∈ state X τ w from ⟨hτ.1, hτ.2.2.symm ▸ ha⟩)]
    next =>
      split
      · exact weight_nonneg τ
      · exact le_rfl
  · have hz : joint X A B u v w t = 0 :=
      sum_eq_zero fun π _ => ite_eq_right (not_exists.mp h π)
    rw [hz]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (marginal_nonneg X A u v)

#print axioms marginal_nonneg
#print axioms site_eq
#print axioms joint_nonneg
#print axioms joint_marginal
#print axioms joint_le
end Dasef.JointMark
