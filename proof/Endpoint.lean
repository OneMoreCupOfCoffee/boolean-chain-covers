import Designation
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat

/-! # Appendix B §4, endpoint laws for a fixed free set -/

noncomputable section
open Finset

namespace Dasef.Designation.Block

private theorem sum_draw {α β : Type} (s : Finset α) (t : Finset β) (g : α → β → ℝ) :
    (∑ x ∈ s, draw t (g x)) = draw t (fun y => ∑ x ∈ s, g x y) := by
  unfold draw
  rw [← sum_div, sum_comm]

private theorem point_total {α : Type} [DecidableEq α] {s t : Finset α}
    (hs : s.Nonempty) (hst : s ⊆ t) : (∑ x ∈ t, point s x) = 1 := by
  have h : t.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hx => hst hx
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  unfold point
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one_div, div_self hn]

def rank (f k : ℕ) := (univ : Finset (Fin f)).powersetCard k

@[simp] theorem mem_rank {f k : ℕ} {X : Finset (Fin f)} :
    X ∈ rank f k ↔ X.card = k := by simp [rank]

@[simp] theorem card_rank (f k : ℕ) : (rank f k).card = f.choose k := by
  rw [rank, card_powersetCard, card_univ, Fintype.card_fin]

variable (p : Block)

theorem upper_total :
    (∑ H ∈ rank p.f (p.k + p.w), p.upper H) = 1 := by
  have h (d : Fin p.c) : p.highs d ⊆ rank p.f (p.k + p.w) := filter_subset _ _
  have hp : (univ : Finset (Fin p.c)).Nonempty := ⟨p.owner ∅, mem_univ _⟩
  unfold upper
  rw [sum_draw]
  simp only [point_total (p.highs_nonempty _) (h _)]
  exact draw_const hp 1

theorem lower_total :
    (∑ G ∈ rank p.f p.k, p.lower G) = 1 := by
  have h (d : Fin p.c) : p.lows d ⊆ rank p.f p.k := by
    intro G hG
    exact mem_rank.mpr (mem_powersetCard.mp hG).2
  have hp : (univ : Finset (Fin p.c)).Nonempty := ⟨p.owner ∅, mem_univ _⟩
  unfold lower
  rw [sum_draw]
  simp only [point_total (p.lows_nonempty _) (h _)]
  exact draw_const hp 1

/-- The uniform permutation is written from physical sites to reference labels.
For a draw from the opposite convention it is the inverse permutation. -/
def oriented {f : ℕ} (P : Finset (Fin f) → ℝ) (X : Finset (Fin f))
    (σ : Equiv.Perm (Fin f)) : ℝ := P (X.map σ.toEmbedding)

theorem orientation_mean {f t : ℕ} (P : Finset (Fin f) → ℝ)
    (ht : (∑ X ∈ rank f t, P X) = 1) (X : Finset (Fin f)) (hX : X.card = t) :
    draw univ (oriented P X) = 1 / (f.choose t : ℝ) := by
  have eq (Y : Finset (Fin f)) (hY : Y ∈ rank f t) :
      draw univ (oriented P Y) = draw univ (oriented P X) := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq X Y (hX.trans (mem_rank.mp hY).symm)
    rw [← hσ, draw, draw]
    congr 1
    refine sum_nbij' (fun τ => σ.trans τ) (fun τ => σ.symm.trans τ)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro τ _
      ext
      simp
    · intro τ _
      ext
      simp
    · intro τ _
      rw [oriented, map_map]
      rfl
  have mass (σ : Equiv.Perm (Fin f)) : (∑ Y ∈ rank f t, oriented P Y σ) = 1 := by
    rw [← ht]
    refine sum_nbij' (fun Y => Y.map σ.toEmbedding) (fun Y => Y.map σ.symm.toEmbedding)
      (fun Y hY => mem_rank.mpr ((card_map _).trans (mem_rank.mp hY)))
      (fun Y hY => mem_rank.mpr ((card_map _).trans (mem_rank.mp hY))) ?_ ?_ (fun _ _ => rfl)
    · intro Y _
      ext
      simp
    · intro Y _
      ext
      simp
  have hp : (f.choose t : ℝ) ≠ 0 := by
    have h : (rank f t).Nonempty := ⟨X, mem_rank.mpr hX⟩
    rw [← card_rank]
    exact Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  have all : (∑ Y ∈ rank f t, draw univ (oriented P Y)) = 1 := by
    rw [sum_draw]
    simp only [mass]
    exact draw_const ⟨Equiv.refl _, mem_univ _⟩ _
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, card_rank] at all
  rw [eq_div_iff hp, mul_comm]
  exact all

theorem upper_mean (H : Finset (Fin p.f)) (hH : H.card = p.k + p.w) :
    draw univ (oriented p.upper H) = 1 / (p.f.choose (p.k + p.w) : ℝ) :=
  orientation_mean _ p.upper_total H hH

theorem lower_mean (G : Finset (Fin p.f)) (hG : G.card = p.k) :
    draw univ (oriented p.lower G) = 1 / (p.f.choose p.k : ℝ) :=
  orientation_mean _ p.lower_total G hG

/-! ## Pointwise bounds

Group the chains that can produce the requested endpoint by the rank of
their first or last set. Each source set has at most one owner. -/

private theorem by_source_rank (endpoint : Finset (Fin p.f)) (n : ℕ)
    (source : Fin p.c → Finset (Fin p.f))
    (pool : Fin p.c → Finset (Finset (Fin p.f)))
    (candidates : ℕ → Finset (Finset (Fin p.f))) (count : ℕ → ℕ)
    (ho : ∀ d, p.owner (source d) = d)
    (hr : ∀ d, (source d).card ∈ Icc p.k (p.k + p.w))
    (he : ∀ d, endpoint ∈ pool d → source d ∈ candidates (source d).card)
    (hc : ∀ d, (pool d).card = count (source d).card)
    (hp : ∀ t ∈ Icc p.k (p.k + p.w), 0 < count t)
    (hd : ∀ t ∈ Icc p.k (p.k + p.w),
      n * (candidates t).card = p.f.choose t * count t) :
    (n : ℝ) * draw univ (fun d => point (pool d) endpoint) ≤ ↑(p.w + 1 : ℕ) := by
  let D := univ.filter (fun d => endpoint ∈ pool d)
  let E := fun t => D.filter (fun d => (source d).card = t)
  have bound (t : ℕ) (ht : t ∈ Icc p.k (p.k + p.w)) :
      n * (E t).card ≤ p.c * count t := by
    have hE : (E t).card ≤ (candidates t).card := by
      apply card_le_card_of_injOn source _ (Function.LeftInverse.injective ho).injOn
      intro d h
      obtain ⟨hd', ht'⟩ := mem_filter.mp h
      rw [← ht']
      exact he d (mem_filter.mp hd').2
    refine (Nat.mul_le_mul_left n hE).trans ?_
    rw [hd t ht]
    exact Nat.mul_le_mul_right _ (p.chain_count.2 t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2)
  have lands : ∀ d ∈ D, (source d).card ∈ Icc p.k (p.k + p.w) := fun d _ => hr d
  have grouped :
      (∑ d, point (pool d) endpoint) =
        ∑ t ∈ Icc p.k (p.k + p.w), ((E t).card : ℝ) / count t := by
    unfold point
    rw [← sum_filter]
    simp_rw [hc]
    rw [← sum_fiberwise_of_maps_to' (g := fun d => (source d).card) lands
      (fun t => 1 / (count t : ℝ))]
    simp only [sum_const, nsmul_eq_mul, mul_one_div]
    rfl
  rw [draw, grouped, card_univ, Fintype.card_fin, ← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr p.c_pos), mul_sum]
  calc
    _ ≤ ∑ _ ∈ Icc p.k (p.k + p.w), (p.c : ℝ) := by
      refine sum_le_sum fun t ht => ?_
      rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (hp t ht))]
      exact_mod_cast bound t ht
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show p.k + p.w + 1 - p.k = p.w + 1 by omega]

private theorem ends (d : Fin p.c) : p.first d ⊆ p.last d := by
  obtain ⟨X, hX, h⟩ := p.cross d
  have hs := p.spans X (hX.symm ▸ p.band.1) (hX.symm ▸ p.band.2)
  rw [h] at hs
  exact hs.1.trans hs.2

theorem upper_bound (H : Finset (Fin p.f)) (hH : H.card = p.k + p.w) :
    (p.f.choose (p.k + p.w) : ℝ) * p.upper H ≤ ↑(p.w + 1 : ℕ) := by
  refine by_source_rank p H _ p.last p.highs (fun t => H.powersetCard t)
    (fun t => (p.f - t).choose (p.k + p.w - t)) (fun d => (p.last_ok d).2)
    ?_ ?_ p.highs_card ?_ ?_
  · exact fun d => mem_Icc.mpr ⟨(p.first_ok d).1.trans (card_le_card (p.ends d)), (p.last_ok d).1⟩
  · exact fun _ h => mem_powersetCard.mpr ⟨(mem_filter.mp h).2, rfl⟩
  · exact fun t _ => Nat.choose_pos (Nat.sub_le_sub_right p.feasible t)
  · intro t ht
    rw [card_powersetCard, hH]
    exact Nat.choose_mul (mem_Icc.mp ht).2

theorem lower_bound (G : Finset (Fin p.f)) (hG : G.card = p.k) :
    (p.f.choose p.k : ℝ) * p.lower G ≤ ↑(p.w + 1 : ℕ) := by
  refine by_source_rank p G _ p.first p.lows
    (fun t => ((univ : Finset (Fin p.f)).powersetCard t).filter (G ⊆ ·))
    (fun t => t.choose p.k) (fun d => (p.first_ok d).2) ?_ ?_ p.lows_card ?_ ?_
  · exact fun d => mem_Icc.mpr ⟨(p.first_ok d).1, (card_le_card (p.ends d)).trans (p.last_ok d).1⟩
  · intro d h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, (mem_powersetCard.mp h).1⟩
  · exact fun _ ht => Nat.choose_pos (mem_Icc.mp ht).1
  · intro t ht
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ G) (hG.trans_le (mem_Icc.mp ht).1),
      card_univ, Fintype.card_fin, hG]
    exact (Nat.choose_mul (mem_Icc.mp ht).1).symm

#print axioms mem_rank
#print axioms card_rank
#print axioms upper_bound
#print axioms lower_bound
#print axioms upper_total
#print axioms lower_total
#print axioms orientation_mean
#print axioms upper_mean
#print axioms lower_mean

end Dasef.Designation.Block
