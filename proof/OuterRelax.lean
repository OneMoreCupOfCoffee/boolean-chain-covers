import OuterBand
import OuterTailBase

/-! Moving at most a comparison length from a distant rank in either
direction leaves the word in the relaxed tail. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

theorem relax (x : Word n r) (a : Side r) {k L : ℕ}
    (h : far n U a a.1 k) (hL : (L:ℝ) ≤ Real.sqrt n)
    (h₁ : k ≤ rank x a.1 + L) (h₂ : rank x a.1 ≤ k + L) :
    x ∈ tail r n U := by
  by_contra hx
  have hi : |(rank x a.1:ℝ) - center n a.1| ≤ U * Real.sqrt n := inside x hx a.1
  obtain ⟨hu,hd⟩ := abs_le.mp hi
  have h₁' : (k:ℝ) ≤ rank x a.1 + (L:ℝ) := by exact_mod_cast h₁
  have h₂' : (rank x a.1:ℝ) ≤ k + (L:ℝ) := by exact_mod_cast h₂
  specialize h rfl
  split at h <;> linarith

#print axioms relax
end Dasef.Outer
