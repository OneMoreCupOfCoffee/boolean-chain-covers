import JointMarkHit
import Mathlib.Tactic.Positivity

/-! Distinct band indices force a change on at least one residue. A common
lower bound on the remaining eligible sites gives a schedule-uniform factor. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)
    [Fintype A] [DecidableEq A] [AddCommGroup A] (H : Fin r → Fin K → A)
    (x : Ω → Letter r) (u : Fin r → Fin K) (m : Fin r → ℕ) (y : Ω → Letter r)

theorem pre_witness (j : Fin r) (hj : t j < u j) :
    ∃ a : A, pre H t (j,a) < pre H u (j,a) ∧ pre H u (j,a) < K := by
  by_contra! h
  have hs : ∀ a : A, pre H u (j,a) ≤ pre H t (j,a) := by
    intro a
    apply le_of_not_gt
    intro ha
    have hk : pre H u (j,a) ≤ (u j).val := by
      exact (card_filter_le _ _).trans_eq (card_range _)
    exact (lt_of_le_of_lt hk (u j).isLt).not_ge (h a ha)
  have hsum := sum_le_sum (s := univ) (fun a _ => hs a)
  change (∑ a, BandShift.earlierCount (H j) (u j) a) ≤
    ∑ a, BandShift.earlierCount (H j) (t j) a at hsum
  rw [BandShift.boundary_count,BandShift.boundary_count] at hsum
  exact hj.not_ge hsum

theorem cost_pair_band (j : Fin r) (hj : t j < u j) {D : ℝ} (hd : 0 < D)
    (hs : ∀ a : A, D ≤ ((d.mf (j,a) - (markView d x (j,a)).card : ℕ) : ℝ)) :
    pairCost d t w l ω s H x u m y ≤ (K : ℝ) / D * cost d t w l ω s H x := by
  obtain ⟨a,ha,hk⟩ := pre_witness t H u j hj
  apply le_trans (cost_pair_le d t w l ω s H x u m y (j,a) ha)
  refine mul_le_mul_of_nonneg_right ?_ (cost_nonneg _ _ _ _ _ _ _ _)
  exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (Nat.sub_le (pre H u (j,a)) (pre H t (j,a))).trans hk.le)
    hd (hs a)

#print axioms pre_witness
#print axioms cost_pair_band
end Dasef.Joint
