import PartitionCount
import PartitionPrice
import CornerReady

/-! Sum over the actual partitions before passing to large K. -/
noncomputable section
namespace Dasef.Partition
open Finset Corner Filter
open scoped Classical Topology

variable {r K B : ℕ}

def total (r K : ℕ) : ℝ :=
  ∑ p : Setoid (Fin r), price (buckets K) K p

theorem tuple_price (g : Fin r → Corner.Group K) :
    price (buckets K) K (Setoid.ker g) =
      ((buckets K).descFactorial (Fintype.card (Set.range g)) : ℝ) *
        (K:ℝ)^(r-Fintype.card (Set.range g)) / (buckets K:ℝ)^r := by
  rw [price,(actual g).2]

theorem lower (r : ℕ) (hB : 0 < B) (hk : 0 < K) :
    1 ≤ ∑ p : Setoid (Fin r), price B K p := by
  have hc : ∑ p : Setoid (Fin r), (B.descFactorial (degree p) : ℝ) = (B:ℝ)^r := by
    exact_mod_cast count r B
  unfold price
  rw [← sum_div,le_div_iff₀ (by positivity),one_mul,← hc]
  refine sum_le_sum fun p _ => le_mul_of_one_le_right (by positivity) ?_
  exact one_le_pow₀ (by exact_mod_cast hk : (1:ℝ) ≤ K)

/-- Includes the ceiling in the physical number of groups. -/
theorem bound (r : ℕ) (hk : 0 < K) (ht : 1 ≤ root K) :
    1 ≤ total r K ∧ total r K ≤
      1 + (Fintype.card (Setoid (Fin r)):ℝ) * (1/root K^4) := by
  have hc : root K^20 ≤ (buckets K:ℝ) := Nat.le_ceil _
  have hb : K ≤ buckets K := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← root_pow K]
    exact (pow_le_pow_right₀ ht (by decide : 16 ≤ 20)).trans hc
  have hB := hk.trans_le hb
  have hq : (K:ℝ)/buckets K ≤ 1/root K^4 := by
    have hp : 0 < root K := lt_of_lt_of_le zero_lt_one ht
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← root_pow K,← pow_add]
    exact hc
  exact ⟨lower r hB hk, (upper r hB hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity)))⟩

theorem limit (r : ℕ) : Tendsto (total r) atTop (𝓝 1) := by
  have hq : Tendsto (fun K : ℕ => 1/root K^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp root_limit)
  have htop : Tendsto (fun K : ℕ =>
      1 + (Fintype.card (Setoid (Fin r)):ℝ) * (1/root K^4)) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using
      (hq.const_mul (Fintype.card (Setoid (Fin r)):ℝ)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ),root_limit.eventually (eventually_ge_atTop 1)]
      with K hk ht
    exact (bound r hk ht).1
  · filter_upwards [eventually_gt_atTop (0:ℕ),root_limit.eventually (eventually_ge_atTop 1)]
      with K hk ht
    exact (bound r hk ht).2

theorem eventual (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, total r K ≤ 1 + ε := by
  filter_upwards [(limit r).eventually (gt_mem_nhds (show (1:ℝ) < 1 + ε by linarith))]
    with K hk
  exact le_of_lt hk

#print axioms tuple_price
#print axioms lower
#print axioms bound
#print axioms limit
#print axioms eventual
end Dasef.Partition
