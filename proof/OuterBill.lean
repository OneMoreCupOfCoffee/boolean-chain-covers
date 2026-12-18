import OuterBand
import OuterTailBase
import CentralRound

/-! One relaxed-tail bound pays the bills of all sides of the grid.
The auxiliary pool scale is held fixed as the tail probability shrinks. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

open Real

def factor (r : ℕ) (C A : ℝ) :=
  (Fintype.card (Side r):ℝ) * 2^r * C * A^r

theorem bill (P : Side r → Central.Perms n) {A C η : ℝ} {L : ℕ}
    (hC : 0 < C) (hη : 0 < η) (hl : 1 ≤ L) (hA : √(n:ℝ) ≤ A*L)
    (hv : (Fintype.card (Word n r):ℝ) ≤ C * (√(n:ℝ))^r * Balance.coefficient r n)
    (ht : ((tail r n U).card:ℝ) ≤ η * Fintype.card (Word n r))
    (hp : ∀ a, L^r * (P a).card ≤ 2^r * (tail r n U).card) :
    ((univ.biUnion P).card:ℝ) ≤ factor r C A * η * Balance.coefficient r n := by
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr hl
  apply le_of_mul_le_mul_left _ (pow_pos hL r)
  have he : ((univ.biUnion P).card:ℝ) ≤ ∑ a, ((P a).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=univ) (t:=P))
  have hx := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA r
  have hq := ht.trans (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC.le)
      (Nat.cast_nonneg _))) hη.le)
  refine le_trans (mul_le_mul_of_nonneg_left he (pow_pos hL r).le) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : Side r, (2:ℝ)^r * (η*(C*(A*L)^r*Balance.coefficient r n)) := by
      refine sum_le_sum fun a _ => ?_
      have ha : (L:ℝ)^r * (P a).card ≤ (2:ℝ)^r * (tail r n U).card := by exact_mod_cast hp a
      exact ha.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,factor,mul_pow]; ring

#print axioms bill
end Dasef.Outer
