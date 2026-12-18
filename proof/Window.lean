import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Transfer a truncated sum to a different layer of integral tables.
The sum on the truncated domain is not renormalized. -/
noncomputable section
namespace Dasef.Window
open Finset
variable {J : Type} [Fintype J]
abbrev State (J : Type) := J → ℤ

def window (F : Finset (State J)) (μ W : J → ℝ) :=
  F.filter (fun x => ∀ j, |(x j : ℝ) - μ j| ≤ W j)

theorem shift_mass (F F' : Finset (State J)) (p : State J → ℝ)
    (d : State J) (μ W c : J → ℝ) (u η : ℝ)
    (hn : ∀ x, 0 ≤ p x) (htot : ∑ y ∈ F', p y = 1)
    (hsub : 1 - η ≤ ∑ y ∈ window F' c (fun _ => u), p y)
    (hlo : ∀ j, W j + |(d j : ℝ)| ≤ μ j)
    (hcenter : ∀ j, u + |c j - μ j| + |(d j : ℝ)| ≤ W j)
    (hf : ∀ x ∈ F, (∀ j, 0 ≤ (x+d) j) → x+d ∈ F')
    (hr : ∀ y ∈ F', (∀ j, 0 ≤ (y-d) j) → y-d ∈ F) :
    (∑ x ∈ window F μ W, p (x+d)) ∈ Set.Icc (1-η) 1 := by
  classical
  have hs : (window F μ W).image (· + d) ⊆ F' := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hw⟩ := mem_filter.mp hx
    apply hf x hx
    intro j
    have a := (abs_le.mp (hw j)).1
    have b := neg_le_abs (d j : ℝ)
    have : 0 ≤ (x j : ℝ) + d j := by linarith [hlo j]
    change 0 ≤ x j + d j
    exact_mod_cast this
  have hl : window F' c (fun _ => u) ⊆ (window F μ W).image (· + d) := by
    intro y hy
    obtain ⟨hy,hw⟩ := mem_filter.mp hy
    have hclose (j : J) : |((y - d) j : ℝ) - μ j| ≤ W j := by
      rw [Pi.sub_apply, Int.cast_sub]
      obtain ⟨h1,h2⟩ := abs_le.mp (hw j)
      have h3 := le_abs_self (c j - μ j)
      have h4 := neg_le_abs (c j - μ j)
      have h5 := le_abs_self (d j : ℝ)
      have h6 := neg_le_abs (d j : ℝ)
      rw [abs_le]
      constructor <;> linarith [hcenter j]
    refine mem_image.mpr ⟨y-d,mem_filter.mpr ⟨hr y hy ?_,hclose⟩, sub_add_cancel _ _⟩
    intro j
    have : 0 ≤ ((y-d) j : ℝ) := by
      linarith [(abs_le.mp (hclose j)).1, hlo j, abs_nonneg (d j : ℝ)]
    exact_mod_cast this
  have inj : Set.InjOn (· + d) (↑(window F μ W) : Set (State J)) :=
    fun _ _ _ _ eq => add_right_cancel eq
  rw [← sum_image inj]
  exact ⟨hsub.trans (sum_le_sum_of_subset_of_nonneg hl (fun x _ _ => hn x)),
    (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hn x)).trans_eq htot⟩

theorem complete {F L : Finset (State J)} (p : State J → ℝ)
    (hn : ∀ x, 0 ≤ p x) (htot : ∑ x ∈ F, p x = 1)
    {η a : ℝ} (hpart : L ⊆ F) (hmass : 1 - η ≤ ∑ x ∈ L, p x)
    (bad : State J → Prop) [DecidablePred bad]
    (h : (∑ x ∈ L, if bad x then p x else 0) ≤ a) :
    (∑ x ∈ F, if bad x then p x else 0) ≤ a + η := by
  classical
  have hgap := sum_sdiff hpart (f := p)
  rw [← sum_sdiff hpart]
  have hle : (∑ x ∈ F \ L, if bad x then p x else 0) ≤ ∑ x ∈ F \ L, p x := by
    refine sum_le_sum fun x _ => ?_
    split <;> simp [hn x]
  linarith

#print axioms shift_mass
#print axioms complete
end Dasef.Window
