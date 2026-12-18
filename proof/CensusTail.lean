import CensusConvert
import MixDisplacement

/-! Uniform physical word bound, specialized to the actual packing law.
All numeric windows, norm bounds and residual margins remain explicit. -/
noncomputable section
namespace Dasef.Census
open Finset Projection Bridge Geometry Gaussian Moments Combine Curvature Real LayerBound
open Corner Words Layout.Schedule
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite
set_option synthInstance.maxSize 512

variable {r K n m : ℕ} {Z : Type}
  (reg : LayoutMap n r K Z) (t : Fin r → Fin K) (w : ℕ) (g : Fin r → Corner.Group K)

abbrev inc := Mix.increment (classes g) (Mix.synced (classes g) (onto g) t)
  (Mix.now (classes g) (onto g) t) t w

/-- The general packing and the specialized schedule can expose different
finite enumerations of the same set of moves. -/
theorem same_total {X Y : Type} [AddCommMonoid Y] {f : X → Y} {v : Y}
    {a b : Fintype X} (h : (∑ i ∈ @Finset.univ X a, f i) = v) :
    (∑ i ∈ @Finset.univ X b, f i) = v := by
  rw [Subsingleton.elim b a]
  exact h

set_option maxHeartbeats 450000 in
theorem raw (marg post start : Letter r → ℕ)
    (hm : 0 < m) (hr : 0 < r) (ht : 1 ≤ root K)
    (hB : r*K ≤ buckets K) (hfree : Nonempty (Pinned.Free (ids g)))
    (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n)
    (htot : ∑ j, marg j = n)
    {L A C B H δ τ : ℝ}
    (z : Letter r → ℝ) (ρ : J (Pinned.Free (ids g)) (Set.range g) (Fin r) (Letter r) → ℝ)
    (hL : 0 < L) (hz : ∀ j, 0 < z j)
    (hA : 0 ≤ A) (hW : ∀ p i, ‖normalized L (inc t w g) p i‖ ≤ A)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hmean : |‖displacement (Ordinary g) L (Mix.total t w)‖ ^ 2 *
      Fintype.card (Set.range g) / Fintype.card (Pinned.Free (ids g))| ≤ C * (theta K)^4)
    (hvar : (Fintype.card (FreeSlot (Mix.now (classes g) (onto g) t)) : ℝ) *
      (4 * Fintype.card (Fin r) * A ^ 2) ^ 2 ≤ B * ((theta K)^4)^2)
    (hρ : ∀ j, 0 ≤ ρ j)
    (hwin : ∀ j, 2 * ρ j ≤ Geometry.mean L z j)
    (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : ∀ a j, |(step (Pinned.Free (ids g)) (Set.range g) (Fin r) (inc t w g) a j : ℝ)| ≤ H)
    (hbudget : (∑ j, 2 * H ^ 2 * ρ j / (Geometry.mean L z j) ^ 2) ≤ δ)
    (hn : ∀ k : ℕ, k ≤ 2*m → ∀ j, 0 ≤ (marg j : ℤ) + k * Mix.total t w j)
    (hcenter : ∀ k : ℕ, k ≤ 2*m → ∀ m' : Letter r → ℕ,
       (∀ j, (m' j : ℤ) = (marg j : ℤ) + k * Mix.total t w j) →
       ∀ j, τ + |Typical.centerState (size n g) m' j - Geometry.mean L z j| + (↑(2*m:ℕ):ℝ) * H ≤
             ρ j - ((↑(2*m:ℕ):ℝ) + 2) * H)
    (hpost : ∀ j, (marg j : ℤ) + Mix.total t w j = post j)
    (hres : 1 - theta K/2 ≤ (Nat.multinomial univ post : ℝ) / Nat.multinomial univ start) :
    let V := (univ : Finset (Fin (2*m)))
    let W := exp (((↑(2*m:ℕ):ℝ) * ((Fintype.card (Ordinary g) : ℝ) * A ^ 2 + 1)) ^ 2)
    let η := lost (Letter r) (size n g) τ
    (∑ x : Conditional.Row n marg,
      if Corner.likelihood reg t w g x.1 <
          (1-theta K) * Nat.multinomial univ start / (Nat.multinomial univ marg:ℝ)
        then (1:ℝ) else 0) ≤
      (Nat.multinomial univ marg:ℝ) *
        ((cost V * (((theta K)^4) ^ m * cap V C B) + 2 ^ (2*m) *
          (W * (η + (exp ((↑(2*m:ℕ):ℝ)^2 * δ) - 1)))) /
          (theta K/2) ^ (2*m) + η + η) := by
  intro V W η
  apply bound reg t w g marg htot hsize
  have hθ : 0 < theta K := div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one ht)
  have hθ1 : theta K ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one ht : 0 < root K)).mpr ht
  have hV : V.card = 2*m := by rw [card_univ, Fintype.card_fin]
  have hn' : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hchoice : ∀ p, Nonempty (Assignment (Pinned.Free (ids g)) (Fin r)
      (Mix.actual (classes g) (onto g) t p)) :=
    Mix.choices (classes g) (onto g) t (ids g) (by rw [Fintype.card_fin]; exact hB)
  have h₁ := Mix.common (classes g) (Mix.synced (classes g) (onto g) t)
    (Mix.now (classes g) (onto g) t) t (Mix.aligned (classes g) (onto g) t) w
  have h₂ := Mix.zero_sum (classes g) (Mix.synced (classes g) (onto g) t)
    (Mix.now (classes g) (onto g) t) t w
  have h₃ := Mix.describes (classes g) (Mix.synced (classes g) (onto g) t)
    (Mix.now (classes g) (onto g) t) t w
  have hq := Mix.uniform_total (Mix.exists_active (classes g) (onto g) t)
  have result := Finite.raw_tail (M := Mix.actual (classes g) (onto g) t)
    (G := Pinned.Free (ids g)) (D := Set.range g) (R := Fin r)
    V hm hV _ hq Mix.uniform_nonneg (inc t w g) (Mix.total t w) h₂ (fun p => same_total (h₁ p)) _ h₃
    L hL z hz hA hW (show 0 < (theta K)^4 by positivity)
    (pow_le_one₀ hθ.le hθ1) hc hb hmean hvar (size n g) marg
    (htot.trans (total_size g reg hsize).symm)
    ρ hρ hwin hH hδ hτ (show 0 < theta K/2 by positivity) hd hbudget
    (by rw [hV]; exact hn) (by rw [hV]; exact hcenter)
    post start hpost (by linarith only [hθ1]) hres
  dsimp only at result
  rw [hV,show 2 * (theta K/2) = theta K by ring] at result
  unfold stat
  rw [calibrate t w (classes g) (onto g) (ids g) inferInstance inferInstance]
  exact result

#print axioms same_total
#print axioms raw
end Dasef.Census
