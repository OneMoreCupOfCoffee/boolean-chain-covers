import SpeedNorm
import SpeedStatement

/-! The actual raw_tail inputs for every tuple of excluded groups and
every band cell, with no dependence on the source table of counts. -/
noncomputable section
namespace Dasef.Speed
open Corner Words Geometry Layout.Schedule Bridge Real Projection Finset Filter
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite

variable {r K n : ℕ} {T : ℝ}

theorem sum_swap {α β : Type} [AddCommMonoid β] {f : α → β} {g : β}
    {a b : Fintype α} (h : (∑ m ∈ @Finset.univ α a, f m) = g) :
    (∑ m ∈ @Finset.univ α b, f m) = g := by
  rw [Subsingleton.elim b a]
  exact h

theorem update_sum (g : Fin r → Corner.Group K) (t : Fin r → Fin K) (w : ℕ) :
    ∀ p, ∑ m, updates g t w p m = Mix.total t w := by
  intro p
  exact sum_swap (Mix.common (classes g) (Mix.synced (classes g) (onto g) t)
    (Mix.now (classes g) (onto g) t) t (Mix.aligned (classes g) (onto g) t) w p)

set_option maxHeartbeats 300000 in
theorem step_bound (hr : 0 < r) (hT : 0 ≤ T) (hl : Large r K)
    (g : Fin r → Corner.Group K) (t : Fin r → Fin K) :
    ∀ a j, |(step (Pinned.Free (ids g)) (Set.range g) (Fin r)
        (updates g t (length T K n - 1)) a j : ℝ)| ≤ 2*(r:ℝ)*T*√(n:ℝ) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hl.hk
  have he : (2*T*√(n:ℝ))/K ≤ 2*(r:ℝ)*T*√(n:ℝ) := by
    calc
      _ ≤ 2*T*√(n:ℝ) := div_le_self (by positivity) hk'
      _ ≤ (2*T*√(n:ℝ))*(r:ℝ) := le_mul_of_one_le_right (by positivity) hr'
      _ = _ := by ring
  refine step_abs _ _ (update_zero g t _) (update_sum g t _) (by positivity)
    ?_ (total_coordinate t hT hl.hk)
  intro p m c
  unfold updates Mix.increment
  exact (delta_abs _ c).trans ((width_bound hT).trans he)

set_option maxHeartbeats 300000 in
theorem bounds (hr : 0 < r) (hT : 0 ≤ T) (hn : 0 < n) (hl : Large r K)
    (g : Fin r → Corner.Group K) (t : Fin r → Fin K) :
    Estimates r K n T g t := by
  have ht : 0 < root K := lt_of_lt_of_le zero_lt_one hl.ht
  have hB : r*K ≤ Fintype.card (Corner.Group K) := by
    rw [Fintype.card_fin]
    exact hl.hB
  refine ⟨positive hr hn hl, by unfold A H; positivity, ?_,
    by unfold theta; positivity, ?_, by unfold C U; positivity,
    by unfold V H; positivity, overlap hr hT hn hl g t, spread hl g t,
    step_bound hr hT hl g t, total_coordinate t hT hl.hk, card g, hB,
    free_nonempty hl g, Mix.choices (classes g) (onto g) t (ids g) hB⟩
  · intro p i
    unfold normalized updates Mix.increment
    exact move_constant hr hT hn hl _
  · exact pow_le_one₀ (by unfold theta; positivity) ((div_le_one ht).mpr hl.ht)

theorem uniform (hr : 0 < r) (hT : 0 ≤ T) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, 0 < n → ∀ (g : Fin r → Corner.Group K)
      (t : Fin r → Fin K), Estimates r K n T g t := by
  filter_upwards [eventually_large r] with K hk
  exact fun _ hn => bounds hr hT hn hk

#print axioms sum_swap
#print axioms update_sum
#print axioms step_bound
#print axioms bounds
#print axioms uniform
end Dasef.Speed
