import OuterBand
import HullGrid

/-! Leaving the half-open grid forces a strict tail on one cut.
At the upper endpoint the two floor operations lose less than K+1,
absorbed by the extra square-root margin. -/
noncomputable section
namespace Dasef.Outer
open Corner Gross Real

theorem window {r K n : ℕ} [NeZero (Stamp.modulus r K n)] {U ε : ℝ}
    (p : Prepared r K n (U+2) ε) (_hU : 0 < U) (hn : (K:ℝ) + 1 ≤ √(n:ℝ))
    (x : Word n r) (hx : ¬ Central.GridWord p x) :
    ∃ a : Side r, ∀ i, far n U a i (rank x i) := by
  unfold Central.GridWord at hx
  obtain ⟨j,hj⟩ := not_forall.mp hx
  by_cases h : Fibre.initial p.s.start j ≤ rank x j
  · refine ⟨(j,true),?_⟩
    intro i hi
    change i = j at hi
    subst i
    change center n j + (U+1)*√(n:ℝ) < (rank x j:ℝ)
    have hge : Fibre.initial p.s.start j + K * length (U+2) K n ≤ rank x j :=
      le_of_not_gt fun e => hj ⟨h,e⟩
    have hr : (Fibre.initial p.s.start j:ℝ) + (K:ℝ)*(length (U+2) K n:ℝ) ≤
        (rank x j:ℝ) := by exact_mod_cast hge
    have hs : center n j - (U+2)*√(n:ℝ) < (Fibre.initial p.s.start j:ℝ) + 1 := by
      rw [p.s.base.2]
      exact Nat.lt_floor_add_one _
    have hk : (0:ℝ) < K := Nat.cast_pos.mpr p.large.hk
    have hl : 2*(U+2)*√(n:ℝ) < ((length (U+2) K n:ℝ)+1) * K :=
      (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
    linarith only [hr,hs,hl,hn]
  · refine ⟨(j,false),?_⟩
    intro i hi
    change i = j at hi
    subst i
    change (rank x j:ℝ) + (U+1)*√(n:ℝ) < center n j
    have hlt : (rank x j:ℝ) < center n j - (U+2)*√(n:ℝ) := by
      rw [p.s.base.2] at h
      exact Nat.lt_of_lt_floor (lt_of_not_ge h)
    linarith only [hlt,sqrt_nonneg (n:ℝ)]

#print axioms window
end Dasef.Outer
