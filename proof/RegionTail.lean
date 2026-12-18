import Conditional
import MarkerRate

/-! Before imposing any marker condition, an excess of letters from a
fixed cut inside a given region is a hypergeometric upper tail. Apply also
to the complementary cut to cover shortages. -/
noncomputable section
namespace Dasef.Conditional
open Finset Real Designation Designation.Block MarkerHash MarkerRate
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

theorem region_tail (m : C → ℕ) (cut : Finset C) (S : Finset (Fin n))
    {r h : ℕ} {δ : ℝ} (hn : 0 < n) (hr : r ≤ n) (hc : ∑ c ∈ cut, m c = r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbig : 8 ≤ δ * S.card)
    (ht : order S.card δ ≤ r) (ht2 : 2 * order S.card δ ≤ n)
    (hg : (S.card : ℝ) * r / n + δ * S.card ≤ (h : ℝ) + 1) :
    (∑ w : Row n m, exceeds S h (sites cut w.1)) ≤
      (Fintype.card (Row n m) : ℝ) * exp (-(δ ^ 2 * S.card / 56)) := by
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have hp : 0 < (S.card : ℝ) := by
    by_contra! hz
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hz]
  have hfit : order S.card δ ≤ h := by
    have horder : (order S.card δ : ℝ) ≤ δ * S.card / 4 :=
      Nat.floor_le (by positivity)
    have horder' : (order S.card δ : ℝ) ≤ (h : ℝ) := by
      linarith [show 0 ≤ (S.card : ℝ)*r/n by positivity]
    exact_mod_cast horder'
  rw [row_sum, hc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (hypergeometric_tail S hr ht hfit).trans ?_
  have hta := tail_exp hn hr hs (C := 1) (by norm_num) hp hδ hδ1 hbig
    (by simp) ht ht2 hg
  norm_num at hta
  exact hta

#print axioms region_tail
end Dasef.Conditional
