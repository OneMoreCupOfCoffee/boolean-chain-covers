import OuterCubeRatio

/-! A local volume bound around the pivot of any feasible band.
The selected ranks lie inside the neighborhood even at the boundary. -/
namespace Dasef.Outer
open Finset Chains

theorem nearby_ranks (f p L : ℕ) (hL : 1 ≤ L) (hf : 8 * L ^ 2 ≤ f) (hp : p ≤ f) :
    ∃ t : Finset ℕ, t.card = L ∧
      ∀ k ∈ t, p ≤ k + L ∧ k ≤ p + L ∧ f.choose p ≤ 2 * f.choose k := by
  by_cases hm : p ≤ f / 2
  · refine ⟨(range L).image (fun d => p+d),?_,?_⟩
    · rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),card_range]
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    have hd' := mem_range.mp hd
    exact ⟨by omega,by omega,(forward f p L hL hf hm d hd'.le).2⟩
  have h (d : ℕ) (hd : d < L) :=
    forward f (f-p) L hL hf (by omega) d hd.le
  refine ⟨(range L).image (fun d => f - (f-p+d)),?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    have ha := (h i (mem_range.mp hi)).1
    have hb := (h j (mem_range.mp hj)).1
    change f - (f-p+i) = f - (f-p+j) at he
    omega
  intro k hk
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
  have hd' := mem_range.mp hd
  obtain ⟨ha,hb⟩ := h d hd'
  rw [Nat.choose_symm hp] at hb
  rw [Nat.choose_symm ha]
  exact ⟨by omega,by omega,hb⟩

theorem cube (b : Band) (L : ℕ) (hL : 1 ≤ L) (hf : 100 * L ^ 2 ≤ b.f) :
    L * b.count ≤ 2 * (near b L).card := by
  obtain ⟨t,ht,hk⟩ := nearby_ranks b.f b.pivot L hL (by omega)
    (b.pivot_band.2.trans b.feasible)
  let U : Finset (Finset (Fin b.f)) := univ
  have hcard (k : ℕ) : (U.filter fun z => z.card = k).card = b.f.choose k := by
    have he : (U.filter fun z => z.card = k) = (univ : Finset (Fin b.f)).powersetCard k := by
      ext z
      simp [U,mem_powersetCard]
    rw [he,card_powersetCard,card_univ,Fintype.card_fin]
  have hsub : (U.filter fun z => z.card ∈ t) ⊆ near b L := by
    intro z hz
    have he := hk _ (mem_filter.mp hz).2
    exact (mem_near b L z).mpr ⟨he.1,he.2.1⟩
  calc
    _ = ∑ _ ∈ t, b.count := by rw [sum_const,smul_eq_mul,ht]
    _ ≤ ∑ k ∈ t, 2 * (U.filter fun z => z.card = k).card := by
      refine sum_le_sum fun k he => ?_
      rw [hcard]
      exact (hk k he).2.2
    _ = 2 * (U.filter fun z => z.card ∈ t).card := by
      rw [← mul_sum,sum_card_fiberwise_eq_card_filter U t Finset.card]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_le_card hsub)

#print axioms nearby_ranks
#print axioms cube
end Dasef.Outer
