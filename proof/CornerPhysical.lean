import CornerFrame
import CornerCost
import FibrePhysical

/-! Place each vector of subsets into the actual word at that corner.
The marker decoder is held fixed on changes in main blocks. -/
noncomputable section
namespace Dasef.Corner.Frame
open Finset Chains Words Conditional
open scoped Classical
variable {A J : Type} {r n : ℕ} {B : A → Fin r → Band}
  {S : J → Finset (Fin n)} (d : Frame B S)

theorem cumulative (w : Word n r) :
    Fibre.initial (Layers.tally w) = ∑ x, ranks (w x) := by
  funext i
  rw [Finset.sum_apply, Fibre.initial, ← Conditional.sites_card]
  simp [sites, Fibre.cut, ranks, sum_boole]

private theorem row (i : Fin r) {f : ℕ} (p : Finset (Fin f)) :
    (∑ k, ranks (chooseLetter i p k)) =
    (∑ _ : Fin f, ranks (right i)) + p.card • Pi.single i 1 := by
  calc
    _ = ∑ k : Fin f, (ranks (right i) + if k ∈ p then Pi.single i 1 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ p <;> simp [chooseLetter,hk,ranks_step]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const]

theorem ranks_render (c : Face r) (a : A) (z : Choices (B a) c) :
    Fibre.initial (Layers.tally (d.render c ⟨a,z⟩)) =
    Fibre.initial (Layers.tally (d.base a)) + (fun i => rank (B a i) (c i)) := by
  rw [cumulative, cumulative, ← Equiv.sum_comp (d.atSite a).symm,
      ← Equiv.sum_comp (d.atSite a).symm (fun x => ranks (d.base a x))]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,render,base,on_free,on_fixed,row,
    card_empty,zero_smul,add_zero]
  rw [sum_add_distrib,add_right_comm]
  congr 1
  funext i
  rw [Finset.sum_apply, sum_eq_single i]
  · simp [(mem_powersetCard.mp (z i).property).2]
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

variable (L : d.Labeling) (m : Face r → Letter r → ℕ)
  (hm : ∀ c, ∑ i, m c i = n)
  (hr : ∀ c a, Fibre.initial (Layers.tally (d.base a)) +
    (fun i => rank (B a i) (c i)) = Fibre.initial (m c))

def put (c : Face r) : Corners B c ↪ Row n (m c) where
  toFun z := ⟨d.render c z,Fibre.initial_unique
    (by rw [Layers.tally_total,Fintype.card_fin,hm])
    ((d.ranks_render c z.1 z.2).trans (hr c z.1))⟩
  inj' := fun _ _ h => d.inject L c (congrArg Subtype.val h)

theorem gap_eq (c : Face r) (a : A) (z : Choices (B a) c) (i : Fin r) :
    let w := d.render c ⟨a,z⟩
    gap (S (d.block a i)) (left i) (right i) w =
      ((B a i).f : ℝ) - 2*(rank (B a i) (c i) : ℝ) := by
  intro w
  have h (v : Letter r) (hp : v = left i ∨ v = right i) :
      countAt (S (d.block a i)) {v} w =
        ∑ k : Fin (B a i).f, if chooseLetter i (z i).val k = v then (1:ℝ) else 0 := by
    have e : countAt (S (d.block a i)) {v} w =
        ∑ x : Fin n, if x ∈ S (d.block a i) ∧ w x = v then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      unfold countAt
      congr 2
      ext x
      simp [sites]
    rw [e, ← Equiv.sum_comp (d.atSite a).symm,Fintype.sum_sum_type,Fintype.sum_sigma]
    have hn : ∀ t, ¬ ((d.atSite a).symm (.inr t) ∈ S (d.block a i) ∧ d.frozen a t = v) := by
      rintro t ⟨ht,he⟩
      rcases hp with h' | h'
      · exact (d.avoids a i t ht).1 (he.trans h')
      · exact (d.avoids a i t ht).2 (he.trans h')
    simp only [w, render, on_free, on_fixed, occupies, hn, ↓reduceIte,
      sum_const_zero, add_zero]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [gap, h _ (.inr rfl), h _ (.inl rfl)]
  have hr' (k : Fin (B a i).f) :
      (if chooseLetter i (z i).val k = right i then (1:ℝ) else 0) =
        1 - (if k ∈ (z i).val then 1 else 0) := by
    by_cases hk : k ∈ (z i).val <;> simp [chooseLetter,hk,distinct]
  have hl' (k : Fin (B a i).f) :
      (if chooseLetter i (z i).val k = left i then (1:ℝ) else 0) =
        (if k ∈ (z i).val then 1 else 0) := by
    by_cases hk : k ∈ (z i).val <;> simp [chooseLetter,hk,(distinct i).symm]
  simp only [hr',hl',sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,mul_one, card_univ,Fintype.card_fin,(mem_powersetCard.mp (z i).property).2]
  ring

theorem put_gap (x y : J → Letter r)
    (hx : ∀ a i, x (d.block a i) = left i) (hy : ∀ a i, y (d.block a i) = right i)
    (c : Face r) (a : A) (i : Fin r) (z : Choices (B a) c) :
    ∃ j, gap (S j) (x j) (y j) (d.put L m hm hr c ⟨a,z⟩).1 =
      (B a i).f - 2*(rank (B a i) (c i) : ℝ) := by
  refine ⟨d.block a i, ?_⟩
  rw [hx,hy]
  exact d.gap_eq c a z i

#print axioms put_gap
#print axioms cumulative
#print axioms ranks_render
#print axioms gap_eq
end Dasef.Corner.Frame
