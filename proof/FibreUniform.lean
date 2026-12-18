import FibreRate
import FibreTail
import FibrePhysical

/-! Use one common safe distance b from the two ends of each region.
The regional tail tests control the cut and its complement. -/
noncomputable section
namespace Dasef.Fibre
open Finset Layers Words Layout Real Realization
open scoped Classical
variable {r : ℕ} (s : Option (Fin r) → ℕ)

def extremes (b : Fin r → ℕ) (j : Fin r) (T : Counts r) :=
  large j (cut (some j)) (s (some j) - b j) T +
  large j (cut (some j))ᶜ (s (some j) - b j) T

def tails (γ : ℝ) := ∑ j, 2 * exp (-(γ ^ 2 * s (some j) / 56))

theorem extremes_nonneg (b : Fin r → ℕ) (j : Fin r) (T : Counts r) :
    0 ≤ extremes s b j T := by
  unfold extremes large
  split_ifs <;> norm_num

theorem noncentral {C : ℝ} (hC : 0 ≤ C) (b : Fin r → ℕ)
    (hb : ∀ j, (s (some j) : ℝ) ≤ C * b j) (T : Counts r)
    (hT : ∀ i, ∑ c, T i c = s i) (h : ¬ Central s C T) :
    1 ≤ ∑ j, extremes s b j T := by
  by_contra! hl
  apply h
  intro j
  have hx := lt_of_le_of_lt (single_le_sum (f := fun i => extremes s b i T)
    (fun i _ => extremes_nonneg s b i T) (mem_univ j)) hl
  have hl' : rowSize T j (cut (some j)) < s (some j) - b j ∧
      rowSize T j (cut (some j))ᶜ < s (some j) - b j := by
    unfold extremes large at hx
    split_ifs at hx <;> first | linarith | exact ⟨by omega,by omega⟩
  have ht : rowSize T j (cut (some j)) + rowSize T j (cut (some j))ᶜ = s (some j) := by
    rw [rowSize, rowSize, sum_add_sum_compl, hT]
  let k := rowSize T j (cut (some j)) - 1
  have he : count T j = rowSize T j (cut (some j)) := rfl
  refine ⟨k, by omega, by omega, (hb j).trans ?_, (hb j).trans ?_⟩ <;>
    apply mul_le_mul_of_nonneg_left _ hC <;> exact Nat.cast_le.mpr (by omega)

def Safety (m : Letter r → ℕ) (C γ : ℝ) (b : Fin r → ℕ) : Prop :=
    (∀ j, (s (some j) : ℝ) ≤ C * b j) ∧
    (∀ j, Fits s m j (cut (some j)) (s (some j) - b j) γ) ∧
    (∀ j, Fits s m j (cut (some j))ᶜ (s (some j) - b j) γ)

theorem loss_bound (m : Letter r → ℕ) (hm : ∑ c, m c = ∑ b, s b)
    {C γ : ℝ} (hC : 0 ≤ C) (b : Fin r → ℕ) (hb : Safety s m C γ b) :
    loss s m C ≤ tails s γ := by
  calc
    _ ≤ ∑ T ∈ tables s m, weight m T * ∑ j, extremes s b j T := by
      refine sum_le_sum fun T hT => ?_
      have hw : 0 ≤ weight m T := by unfold weight; positivity
      split
      · exact mul_nonneg hw (sum_nonneg fun j _ => extremes_nonneg s b j T)
      · exact le_mul_of_one_le_right hw
          (noncentral s hC b hb.1 T ((mem_tables _ _ _).mp hT).1 (by assumption))
    _ = ∑ j, ∑ T ∈ tables s m, weight m T * extremes s b j T := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      simp only [extremes, mul_add, sum_add_distrib, two_mul]
      exact add_le_add (large_tail s m hm _ _ _ (hb.2.1 j)) (large_tail s m hm _ _ _ (hb.2.2 j))

variable {Ω G R A : Type} [Fintype Ω] {K : ℕ} [NeZero K]
    [AddCommGroup A] [DecidableEq A] [Fintype A]
    (ρ : ∀ j, Fin (s (some j)) → A)
    (d : Plan Ω (Index r K) G R A r)

/-- Bounds for the actual denominator used by Realization.average.
No event on a marker hash has yet been imposed on the layer law. -/
theorem uniform (e : Sites s ≃ Ω) (he : ∀ x, d.residue (e x) = tag s ρ x)
    (m : Letter r → ℕ) (hm : ∑ c, m c = ∑ i, s i)
    {C γ δ U : ℝ} (hC : 0 < C) (b : Fin r → ℕ) (hb : Safety s m C γ b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsmall : δ * C ≤ 4) (hbig : 8 ≤ δ * U)
    (hU : ∀ j, C * (U * Fintype.card A) ≤ s (some j))
    (hbal : Balanced s ρ) (hd : δ + Fintype.card A * err (Fintype.card A) C δ U ≤ 1)
    (H : Fin r → Fin K → A) :
    let M : ℝ := Fintype.card A
    let ε := δ + M * err M C δ U
    let L : ℝ := Nat.multinomial univ m
    let N : ℝ := (fibre d H (initial m)).card
    (1 - tails s γ) * (1 - ε) ^ r * L / M ^ r ≤ N ∧
      N ≤ ((1 + ε) ^ r + M ^ r * tails s γ) * L / M ^ r := by
  dsimp only
  rw [physical s ρ d H e he m hm]
  exact row_bounds s ρ m hm hC hδ hδ1 hsmall hbig hU hbal (loss_bound s m hm hC.le b hb)
    hd (fun j => H j 0)

#print axioms extremes_nonneg
#print axioms noncentral
#print axioms loss_bound
#print axioms uniform
end Dasef.Fibre
