import SafeCounts

/-! Consequences of the same single lower count test for both kinds of rows. -/
noncomputable section
namespace Dasef.Safe
open Finset Drift Corner Words Layout Filter
open scoped Classical
variable {n r K : ℕ} {A : Type} {s : Finset (Fin n)} {x : Word n r}

theorem marker [DecidableEq A] (reg : LayoutMap n r K A) (x : Word n r)
    (h : ∀ z, good (univ.filter fun k => reg k = .inl z) x) :
    Stock.Regular reg x := by
  intro z i
  have switch {p q : Fin n → Prop} {a b : DecidablePred p} {c d : DecidablePred q}
      (hh : |((@Finset.filter _ p a univ).card:ℝ) - (@Finset.filter _ q c univ).card / ((r:ℝ)+1)| ≤
        (@Finset.filter _ q c univ).card / scale n) :
      |((@Finset.filter _ p b univ).card:ℝ) - (@Finset.filter _ q d univ).card / ((r:ℝ)+1)| ≤
        (@Finset.filter _ q d univ).card / scale n := by
    rw [Subsingleton.elim b a,Subsingleton.elim d c]
    exact hh
  have hm := deviation (h z) i
  rw [filter_filter] at hm
  unfold Stock.sites
  exact switch hm

theorem tenth (hx : 10*((r:ℝ)+1) ≤ scale n) (h : good s x) (i : Letter r) :
    |((s.filter fun k => x k = i).card:ℝ) - (s.card:ℝ) / ((r:ℝ)+1)| ≤
      ((s.card:ℝ) / ((r:ℝ)+1)) / 10 := by
  refine (deviation h i).trans ?_
  rw [div_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)

theorem tenth_bounds (hx : 10*((r:ℝ)+1) ≤ scale n) (h : good s x) (i : Letter r) :
    let μ := (s.card:ℝ) / ((r:ℝ)+1)
    let c := ((s.filter fun k => x k = i).card:ℝ)
    9/10*μ ≤ c ∧ c ≤ 11/10*μ := by
  dsimp only
  obtain ⟨ha,hb⟩ := abs_le.mp (tenth hx h i)
  constructor <;> linarith

theorem eventually_tenth (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset (Fin n)) (x : Word n r), good s x →
      ∀ i : Letter r, |((s.filter fun k => x k = i).card:ℝ) -
        (s.card:ℝ) / ((r:ℝ)+1)| ≤ ((s.card:ℝ)/((r:ℝ)+1)) / 10 := by
  filter_upwards [scale_limit.eventually (eventually_ge_atTop (10*((r:ℝ)+1)))] with n hx
  exact fun _ _ h => tenth hx h

#print axioms marker
#print axioms tenth
#print axioms tenth_bounds
#print axioms eventually_tenth
end Dasef.Safe
