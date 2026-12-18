import Window
import Transport

/-! Outside the support the extension by log-factorials disagrees with the
combinatorial convention. Set the likelihood ratio to zero there. -/
noncomputable section
namespace Dasef.Supported
open Finset
variable {J S : Type} [Fintype J] [Fintype S]

def ratio (H : (J → ℤ) → ℝ) (x d : J → ℤ) : ℝ :=
  if ∀ j, 0 ≤ (x+d) j then Transport.ratio H x d else 0

theorem valid (H : (J → ℤ) → ℝ) (x d : J → ℤ) (h : ∀ j, 0 ≤ (x+d) j) :
    ratio H x d = Transport.ratio H x d := ite_eq_left h

theorem impossible (H : (J → ℤ) → ℝ) (x d : J → ℤ) (h : ∃ j, (x+d) j < 0) :
    ratio H x d = 0 := by
  obtain ⟨j,hj⟩ := h
  exact ite_eq_right (fun h => (not_lt.mpr (h j)) hj)

theorem pay (H : (J → ℤ) → ℝ) (p : S → ℝ) (d : S → J → ℤ)
    (F : Finset (J → ℤ)) (c : J → ℝ) {τ loss t b : ℝ}
    (htot : ∑ x ∈ F, Real.exp (-H x) = 1)
    (hgood : 1 - loss ≤ ∑ x ∈ Window.window F c (fun _ => τ), Real.exp (-H x))
    (hvalid : ∀ s j, τ + |(d s j : ℝ)| ≤ c j)
    (h : (∑ x ∈ F, if (∑ s, p s * Transport.ratio H x (d s)) ≤ t
           then Real.exp (-H x) else 0) ≤ b) :
    (∑ x ∈ F, if (∑ s, p s * ratio H x (d s)) ≤ t
           then Real.exp (-H x) else 0) ≤ b + loss := by
  let L := Window.window F c (fun _ => τ)
  have sub : L ⊆ F := filter_subset _ _
  apply Window.complete (fun x => Real.exp (-H x)) (fun x => (Real.exp_pos _).le)
    htot sub hgood (fun x => (∑ s, p s * ratio H x (d s)) ≤ t)
  apply le_trans _ h
  have eq (x) (hx : x ∈ L) (s) : ratio H x (d s) = Transport.ratio H x (d s) := by
    apply valid
    intro j
    have hw : |(x j : ℝ) - c j| ≤ τ := (mem_filter.mp hx).2 j
    have h0 : 0 ≤ (x j : ℝ) + d s j := by
      linarith [(abs_le.mp hw).1, hvalid s j, neg_le_abs (d s j : ℝ)]
    change 0 ≤ x j + d s j
    exact_mod_cast h0
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun x => if (∑ s, p s * Transport.ratio H x (d s)) ≤ t then Real.exp (-H x) else 0)
    (by intros; split <;> simp [(Real.exp_pos _).le]))
  exact le_of_eq (sum_congr rfl (fun x hx => by simp only [eq x hx]))

#print axioms valid
#print axioms impossible
#print axioms pay
end Dasef.Supported
