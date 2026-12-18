import OuterTailBase
import Mathlib.Order.Interval.Finset.Nat

/-! An integer box for all typical cumulative ranks. Equal cumulative
ranks and equal total length determine the letter multiplicities. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Real
open scoped Classical
variable {r n : ℕ}

def layer (n : ℕ) (a : Fin r → ℕ) :=
  univ.filter fun x : Word n r => Fibre.initial (Layers.tally x) = a

theorem layer_bound (n : ℕ) (a : Fin r → ℕ) :
    ((layer n a).card : ℝ) ≤ Balance.coefficient r n := by
  by_cases h : (layer n a).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hs : layer n a ⊆ Layers.words (Fin n) (Layers.tally x) := by
      intro y hy
      apply (Layers.mem_words _ _).mpr
      exact Fibre.initial_unique ((Layers.tally_total y).trans (Layers.tally_total x).symm)
        ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Layers.words_card _ (Layers.tally_total x)]
    exact (Balance.maximum r n).2.1 _ ((Layers.tally_total x).trans (Fintype.card_fin _))
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact Nat.cast_nonneg _

def width (n : ℕ) (U : ℝ) := ⌊2*U*sqrt n⌋₊ + 2

def interval (n : ℕ) (U : ℝ) (j : Fin r) :=
  let b := ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - U*sqrt n⌋₊
  Ico b (b + width n U)

theorem interval_card (n : ℕ) (U : ℝ) (j : Fin r) :
    (interval n U j).card = width n U := by
  simp [interval,Nat.card_Ico]

theorem member (x : Word n r) {U : ℝ} (hx : x ∉ tail r n U) (j : Fin r) :
    Fibre.initial (Layers.tally x) j ∈ interval n U j := by
  let t := ((j.val+1:ℝ)*((n:ℝ)/(r+1))) - U*sqrt n
  have h := abs_le.mp (inside x hx j)
  rw [interval,mem_Ico]
  constructor
  · exact Nat.floor_le_of_le (by linarith)
  · have hh : (Fibre.initial (Layers.tally x) j : ℝ) <
        ((⌊t⌋₊ + width n U : ℕ) : ℝ) := by
      rw [Nat.cast_add,width,Nat.cast_add,Nat.cast_ofNat]
      have ht := Nat.lt_floor_add_one t
      unfold t at *
      linarith [Nat.lt_floor_add_one (2*U*sqrt n)]
    exact Nat.cast_lt.mp hh

theorem count_box (r n : ℕ) (U : ℝ) :
    ((univ \ tail r n U).card : ℝ) ≤ (width n U : ℝ)^r * Balance.coefficient r n := by
  let D := Fintype.piFinset (interval (r:=r) n U)
  have hc : D.card = (width n U)^r := by
    simp [D,Fintype.card_piFinset,interval_card]
  have hs : univ \ tail r n U ⊆ D.biUnion (layer n) := by
    intro x hx
    exact mem_biUnion.mpr ⟨Fibre.initial (Layers.tally x),
      Fintype.mem_piFinset.mpr (member x (mem_sdiff.mp hx).2),
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ ≤ ((∑ a ∈ D, (layer n a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ D, (Balance.coefficient r n : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a _ => layer_bound n a
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow]

#print axioms layer_bound
#print axioms interval_card
#print axioms member
#print axioms count_box
end Dasef.Outer
