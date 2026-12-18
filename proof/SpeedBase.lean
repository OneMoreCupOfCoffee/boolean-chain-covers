import CornerReady
import CornerGroup
import MixDisplacement
import RawTail

/-! The bounds at the actual rounded bucket count are uniform over
the partition and all current group choices. -/
noncomputable section
namespace Dasef.Speed
open Corner Filter Real Projection Layout.Schedule
open scoped Classical

def L (r K n : ℕ) : ℝ := (n:ℝ)/((r:ℝ)*buckets K*((r:ℝ)+1))
def H (r : ℕ) (T : ℝ) : ℝ := √(8*(r:ℝ)*((r:ℝ)+1)^2*T^2)
def A (r K : ℕ) (T : ℝ) : ℝ := H r T / (root K)^6
def U (r : ℕ) (T : ℝ) : ℝ := (2*(r:ℝ)*T)^2*((r:ℝ)+1)^2
def C (r : ℕ) (T : ℝ) : ℝ := 2 * U r T * (r:ℝ)
def V (r : ℕ) (T : ℝ) : ℝ := 16 * (r:ℝ)^3 * (H r T)^4

structure Large (r K : ℕ) : Prop where
  hk : 0 < K
  ht : 1 ≤ root K
  hB : r*K ≤ buckets K
  hhalf : 2*r ≤ buckets K

theorem eventually_large (r : ℕ) : ∀ᶠ K : ℕ in atTop, Large r K := by
  filter_upwards [eventually_ge_atTop 2,root_limit.eventually (eventually_ge_atTop 1),
      root_limit.eventually (eventually_ge_atTop (r:ℝ))] with K hk ht hr
  have h : r*K ≤ buckets K := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, ← root_pow K]
    calc
      _ ≤ root K * root K^16 := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = root K^17 := by ring
      _ ≤ root K^20 := pow_le_pow_right₀ ht (by decide)
      _ ≤ _ := Nat.le_ceil _
  exact ⟨by omega,ht,h,by rw [mul_comm]; exact (Nat.mul_le_mul_left r hk).trans h⟩

variable {r K n : ℕ} {T : ℝ}

theorem bucket_pos (h : Large r K) : 0 < buckets K := by
  have h1 : (1:ℝ) ≤ buckets K :=
    (one_le_pow₀ (n := 20) h.ht).trans (Nat.le_ceil _)
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith)

theorem positive (hr : 0 < r) (hn : 0 < n) (h : Large r K) : 0 < L r K n := by
  have := bucket_pos h
  unfold L
  positivity

theorem class_count (g : Fin r → Corner.Group K) : Fintype.card (Set.range g) ≤ r := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective (classes g) (onto g)

theorem card (g : Fin r → Corner.Group K) :
    Fintype.card (Block (Pinned.Free (ids g)) (Set.range g) (Fin r)) = r*buckets K := by
  have h : Fintype.card (Set.range g) ≤ Fintype.card (Corner.Group K) :=
    Fintype.card_le_of_injective _ (ids g).injective
  unfold Block
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← Nat.add_mul,
    Pinned.free_card,Nat.sub_add_cancel h,Fintype.card_fin]
  rw [mul_comm,Fintype.card_fin]
  rfl

theorem free_lower (h : Large r K) (g : Fin r → Corner.Group K) :
    root K ^ 20 / 2 ≤ (Fintype.card (Pinned.Free (ids g)) : ℝ) := by
  have hsub : Fintype.card (Set.range g) ≤ buckets K := by
    have := class_count g
    have := h.hhalf
    omega
  have hleft : (Fintype.card (Set.range g) : ℝ) ≤ r := by exact_mod_cast class_count g
  have hright : 2*(r:ℝ) ≤ buckets K := by exact_mod_cast h.hhalf
  rw [Pinned.free_card, Fintype.card_fin]
  change _ ≤ ((buckets K - Fintype.card (Set.range g) : ℕ) : ℝ)
  rw [Nat.cast_sub hsub]
  have hceil : root K ^ 20 ≤ (buckets K:ℝ) := Nat.le_ceil _
  linarith

theorem free_nonempty (h : Large r K) (g : Fin r → Corner.Group K) :
    Nonempty (Pinned.Free (ids g)) := by
  have hroot : 0 < root K := lt_of_lt_of_le zero_lt_one h.ht
  exact Fintype.card_pos_iff.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) (free_lower h g)))

theorem slot_count (g : Fin r → Corner.Group K) (t : Fin r → Fin K) :
    (Fintype.card (FreeSlot (Mix.now (classes g) (onto g) t)) : ℝ) ≤
      (r:ℝ) * (root K)^16 := by
  rw [root_pow, ← Nat.cast_mul]
  apply Nat.cast_le.mpr
  change Fintype.card (Pinned.Free (pin (Mix.now (classes g) (onto g) t))) ≤ _
  rw [Pinned.free_card,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (class_count g))

#print axioms eventually_large
#print axioms bucket_pos
#print axioms positive
#print axioms class_count
#print axioms card
#print axioms free_lower
#print axioms free_nonempty
#print axioms slot_count
end Dasef.Speed
