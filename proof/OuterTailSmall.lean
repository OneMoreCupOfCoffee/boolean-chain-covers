import OuterTailRank

/-! A finite Gaussian tail at the square-root scale, by the union of
single-letter lower deviations under the unrestricted word law. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Real Filter
open scoped Classical

theorem concentration (r : ℕ) {n : ℕ} (hn : 0 < n) {U : ℝ} (hU : 0 ≤ U) :
    ((tail r n U).card : ℝ) ≤
      (((r:ℝ)+1) * exp (-(U^2 / (4*((r:ℝ)+1))))) * Fintype.card (Word n r) := by
  let δ := U / sqrt n
  let q := (r:ℝ)+1
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < sqrt (n:ℝ) := sqrt_pos_of_pos hn'
  have hd : 0 ≤ δ := div_nonneg hU hs.le
  have hδ : (1-δ)*(n:ℝ) = (n:ℝ) - U*sqrt n := by
    have he : δ*n = U*sqrt n := by
      change U / sqrt (n:ℝ) * n = _
      rw [div_mul_eq_mul_div,div_eq_iff hs.ne',mul_assoc,Real.mul_self_sqrt hn'.le]
    rw [sub_mul,one_mul,he]
  have hexp : -(n:ℝ)*δ^2/(4*q) = -(U^2/(4*q)) := by
    unfold δ
    rw [div_pow,sq_sqrt hn'.le,neg_mul,mul_div_cancel₀ _ hn'.ne',neg_div]
  let bad := fun i : Letter r => univ.filter fun x : Word n r =>
    ((univ.filter fun k => x k = i).card:ℝ) < (1-δ)*n/q
  have hu : tail r n U ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨j,hj⟩ := (mem_tail x).mp hx
    by_contra he
    refine (rank_control x (mul_nonneg hU hs.le) ?_ j).not_gt hj
    intro i
    rw [← hδ,Layers.tally,Fintype.card_subtype]
    exact le_of_not_gt fun h => he
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have hcnt : ((tail r n U).card:ℝ) ≤ ∑ i : Letter r, ((bad i).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)
  have hb (i : Letter r) : ((bad i).card : ℝ) ≤
      (Fintype.card (Word n r) : ℝ) * exp (-(U^2/(4*q))) := by
    rw [← hexp]
    have h := Sample.small (univ : Finset (Fin n)) i hd
    simp only [card_univ,Fintype.card_fin] at h
    exact h
  refine (hcnt.trans (sum_le_sum fun i _ => hb i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  unfold q
  ring

theorem small (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n : ℕ in atTop,
      ((tail r n U).card : ℝ) ≤ η * Fintype.card (Word n r) := by
  let q := (r:ℝ)+1
  have hq : 0 < q := by unfold q; positivity
  let U := sqrt ((q / η) * (4*q))
  have hp : 0 < U := sqrt_pos_of_pos (by positivity)
  have hb : q * exp (-(U^2/(4*q))) ≤ η := by
    unfold U
    rw [sq_sqrt (by positivity),mul_div_cancel_right₀ _ (by positivity),exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    exact (div_le_iff₀' hη).mp (by linarith [add_one_le_exp (q/η)])
  refine ⟨U,hp,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (concentration r hn hp.le).trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

#print axioms concentration
#print axioms small
end Dasef.Outer
