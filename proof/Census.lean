import Conditional

/-! Transport every physical word from a given letter layer to a word
on dependent rows by a fixed site permutation. -/
noncomputable section
namespace Dasef.Census
open Finset Layers Conditional

variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  {n : ℕ} (group : Fin n → B) (s : B → ℕ) (fit : ∀ b, tally group b = s b)

def labels (b : B) : Fin (s b) ≃ {x // group x = b} :=
  (Fintype.equivFinOfCardEq (fit b)).symm

def serial : Sites s ≃ Fin n :=
  (Equiv.sigmaCongrRight (labels group s fit)).trans (Equiv.sigmaFiberEquiv group)

omit [Fintype C] in
theorem preserved (w : Fin n → C) :
    tally (w ∘ serial group s fit) = tally w := by
  funext c
  exact Fintype.card_congr (Equiv.subtypeEquiv (serial group s fit) (by intro; rfl))

def series (m : C → ℕ) : Row n m ≃ {w : Sites s → C // tally w = m} where
  toFun w := ⟨w.1 ∘ serial group s fit,(preserved group s fit w.1).trans w.2⟩
  invFun v := ⟨v.1 ∘ (serial group s fit).symm, by
    rw [← preserved group s fit, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact v.2⟩
  left_inv w := Subtype.ext (by funext x; simp)
  right_inv v := Subtype.ext (by funext x; simp)

def counts (w : Fin n → C) (b : B) (c : C) : ℕ :=
  (univ.filter fun x => group x = b ∧ w x = c).card

omit [Fintype C] [Fintype B] in
theorem count_eq (w : Fin n → C) : table s (w ∘ serial group s fit) = counts group w := by
  funext b c
  unfold table counts tally
  rw [Fintype.card_subtype]
  refine card_bij (fun i _ => (labels group s fit b i).val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(labels group s fit b i).property,(mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact (labels group s fit b).injective (Subtype.ext h)
  · intro x hx
    obtain ⟨hx', hw⟩ := (mem_filter.mp hx).2
    obtain ⟨i, hi⟩ := (labels group s fit b).surjective ⟨x,hx'⟩
    have he : (labels group s fit b i).val = x := congrArg Subtype.val hi
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,show w (labels group s fit b i).val = c by rw [he,hw]⟩,he⟩

include fit in
theorem total : (∑ b, s b) = n := by
  simp_rw [← fit]
  rw [tally_total, Fintype.card_fin]

include fit in
theorem expectation (m : C → ℕ) (hm : ∑ c, m c = n) (F : (B → C → ℕ) → ℝ) :
    (∑ w : Row n m, F (counts group w.1)) =
      (Nat.multinomial univ m : ℝ) * ∑ T ∈ tables s m, weight m T * F T := by
  have h := hm.trans (total group s fit).symm
  have hp : (Nat.multinomial univ m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  rw [← expected_table s m h F,layer_card s m h,mul_div_cancel₀ _ hp]
  rw [sum_subtype (words (Sites s) m) (p := fun w => tally w = m) (by intro; exact mem_words _ _),
    ← Equiv.sum_comp (series group s fit m)]
  refine sum_congr rfl fun w _ => ?_
  exact congrArg F (count_eq group s fit w.1).symm

#print axioms preserved
#print axioms count_eq
#print axioms total
#print axioms expectation
end Dasef.Census
