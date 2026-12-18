import SpeedBase

/-! Hypotheses for the synchronized input to the finite likelihood theorem. -/
noncomputable section
namespace Dasef.Speed
open Corner Words Geometry Layout.Schedule Bridge Real Projection Finset
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite

variable {r K n : ℕ} {T : ℝ}

abbrev updates (g : Fin r → Corner.Group K) (t : Fin r → Fin K) (w : ℕ) :=
  Mix.increment (classes g) (Mix.synced (classes g) (onto g) t)
    (Mix.now (classes g) (onto g) t) t w

structure Estimates (r K n : ℕ) (T : ℝ) (g : Fin r → Corner.Group K)
    (t : Fin r → Fin K) : Prop where
  hL : 0 < L r K n
  hA : 0 ≤ A r K T
  hW : ∀ p i, ‖normalized (L r K n) (updates g t (length T K n - 1)) p i‖ ≤ A r K T
  hr : 0 < (theta K)^4
  hr1 : (theta K)^4 ≤ 1
  hc : 0 ≤ C r T
  hb : 0 ≤ V r T
  hmean : |‖displacement (Block (Pinned.Free (ids g)) (Set.range g) (Fin r)) (L r K n)
        (Mix.total t (length T K n - 1))‖^2 *
      Fintype.card (Set.range g) / Fintype.card (Pinned.Free (ids g))| ≤ C r T * (theta K)^4
  hvar : (Fintype.card (FreeSlot (Mix.now (classes g) (onto g) t)) : ℝ) *
      (4 * Fintype.card (Fin r) * (A r K T)^2)^2 ≤ V r T * ((theta K)^4)^2
  hd : ∀ a j, |(step (Pinned.Free (ids g)) (Set.range g) (Fin r)
        (updates g t (length T K n - 1)) a j : ℝ)| ≤ 2*(r:ℝ)*T*√(n:ℝ)
  hu : ∀ j, |(Mix.total t (length T K n - 1) j : ℝ)| ≤ 2*(r:ℝ)*T*√(n:ℝ)
  hcard : Fintype.card (Block (Pinned.Free (ids g)) (Set.range g) (Fin r)) = r*buckets K
  hB : r*K ≤ Fintype.card (Corner.Group K)
  hfree : Nonempty (Pinned.Free (ids g))
  hchoices : ∀ p, Nonempty (Assignment (Pinned.Free (ids g)) (Fin r)
    (Mix.actual (classes g) (onto g) t p))

theorem update_zero (g : Fin r → Corner.Group K) (t : Fin r → Fin K) (w : ℕ) :
    ∀ p i, ∑ q, updates g t w p i q = 0 :=
  Mix.zero_sum _ _ _ _ w

#print axioms update_zero
end Dasef.Speed
