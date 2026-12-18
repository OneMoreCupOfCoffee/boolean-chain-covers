import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial bounds for the actual marker layout. Write x=n^(1/20).
Ordinary cells and margins use the exponents (20,19,18), special cells
(18,14,8), for the reference size, radius, and center error respectively. -/
noncomputable section
namespace Dasef.Envelopes
open Filter Topology Finset

/-- A common window for each translated margin table, retaining room for
the typical fluctuation x^12 and all partial shifts of size H x^10. -/
theorem room {a b e : ℕ} {x l C H v μ d : ℝ} (hx : 1 ≤ x)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hv : 0 ≤ v)
    (ha : b + 1 ≤ a) (hb : 13 ≤ b) (he : e + 1 ≤ b)
    (hl : 0 < l) (hμ : l * x^a ≤ μ) (hd : |d| ≤ C*x^e)
    (hx₁ : 2 ≤ l*x) (hx₂ : 1 + C + (2*v+2)*H ≤ x) :
    2*x^b ≤ μ ∧ x^12 + |d| + v*(H*x^10) ≤ x^b - (v+2)*(H*x^10) := by
  have hx0 : 0 < x := by linarith
  constructor
  · calc
      _ ≤ (l*x)*x^b := mul_le_mul_of_nonneg_right hx₁ (by positivity)
      _ = l*x^(b+1) := by rw [pow_succ]; ring
      _ ≤ l*x^a := by gcongr
      _ ≤ μ := hμ
  · have hd' := hd.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (show e ≤ b-1 by omega)) hc)
    have hh' := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (show 10 ≤ b-1 by omega))
        (show 0 ≤ (2*v+2)*H by positivity)
    have ht := pow_le_pow_right₀ hx (show 12 ≤ b-1 by omega)
    have hval := mul_le_mul_of_nonneg_right hx₂ (show 0 ≤ x^(b-1) by positivity)
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)] at hval
    linarith

theorem one_term {a b : ℕ} {x l H μ : ℝ} (hx : 1 ≤ x)
    (hab : 21 + b ≤ a*2) (hl : 0 < l) (hμ : l * x^a ≤ μ) :
    2 * (H * x^10)^2 * x^b / μ^2 ≤ (2 * H^2 / l^2) / x := by
  have hx0 : 0 < x := by linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  rw [div_le_div_iff₀ (by positivity) hx0, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ = 2*H^2*(l^2*x^(21+b)) := by rw [pow_add]; ring
    _ ≤ 2*H^2*(l^2*x^(a*2)) := by gcongr
    _ = 2*H^2*(l*x^a)^2 := by rw [mul_pow, pow_mul]
    _ ≤ _ := by gcongr

/-- A common budget for all coordinates including the motionless special row. -/
theorem budget {I : Type} [Fintype I] {x l H : ℝ} (hx : 1 ≤ x) (hl : 0 < l)
    (μ ρ : I → ℝ)
    (h : ∀ j, (l*x^20 ≤ μ j ∧ ρ j = x^19) ∨ (l*x^18 ≤ μ j ∧ ρ j = x^14)) :
    (∑ j, 2*(H*x^10)^2*ρ j / (μ j)^2) ≤
      (Fintype.card I : ℝ) * (2*H^2/l^2) / x := by
  calc
    _ ≤ ∑ _j : I, (2*H^2/l^2) / x := by
      refine sum_le_sum fun j _ => ?_
      rcases h j with ⟨hμ, hr⟩ | ⟨hμ, hr⟩ <;>
        rw [hr] <;> exact one_term hx (by decide) hl hμ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc]

theorem lost_eq {x : ℝ} (hx : 0 < x) (q : ℝ) :
    q * x^20 / (x^12)^2 = q / x^4 := by field_simp

theorem vanishing {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (q C : ℝ) :
    Tendsto (fun n => q / (x n)^4) atTop (𝓝 0) ∧
    Tendsto (fun n => C / x n) atTop (𝓝 0) :=
  ⟨tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hx),
    tendsto_const_nhds.div_atTop hx⟩

#print axioms room
#print axioms one_term
#print axioms budget
#print axioms lost_eq
#print axioms vanishing
end Dasef.Envelopes
