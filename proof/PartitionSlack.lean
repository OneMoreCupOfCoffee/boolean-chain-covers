import Partition

/-! Include the common slack factor of §6, and allow a different vanishing
relative error for each fixed partition and sufficiently large K. -/
noncomputable section
namespace Dasef.Partition
open Finset Corner Filter
open scoped Classical Topology

def slack (K : ℕ) : ℝ := (1 + theta K) / (1 - theta K)

theorem slack_limit : Tendsto slack atTop (𝓝 1) := by
  have h : Tendsto theta atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_limit
  simpa only [sub_zero,add_zero,div_one] using!
    (h.const_add 1).div (h.const_sub 1) (by norm_num)

theorem weighted_limit (r : ℕ) :
    Tendsto (fun K => slack K * total r K) atTop (𝓝 1) := by
  simpa only [one_mul] using! slack_limit.mul (limit r)

theorem weighted (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ M : ℝ, 0 ≤ M →
      (∑ p : Setoid (Fin r), slack K * M * price (buckets K) K p) ≤ (1+ε)*M := by
  filter_upwards [(weighted_limit r).eventually (gt_mem_nhds
    (show (1:ℝ) < 1+ε by linarith))] with K hk
  intro M hM
  rw [← mul_sum,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hk) hM

theorem fixed_limit (r K : ℕ) (e : Setoid (Fin r) → ℕ → ℝ)
    (he : ∀ p, Tendsto (e p) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ p, (1+e p n) * slack K * price (buckets K) K p)
      atTop (𝓝 (slack K * total r K)) := by
  unfold total
  rw [mul_sum]
  refine tendsto_finsetSum _ fun p _ => ?_
  simpa only [add_zero,one_mul] using!
    (((he p).const_add 1).mul_const (slack K)).mul_const (price (buckets K) K p)

/-- First let n grow at fixed K, then let K grow. No joint convergence
or common rate in K is required of the relative errors. -/
theorem iterated (r : ℕ) (e : ℕ → Setoid (Fin r) → ℕ → ℝ)
    (he : ∀ᶠ K in atTop, ∀ p, Tendsto (e K p) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, 0 ≤ M →
      (∑ p, (1+e K p n) * slack K * M * price (buckets K) K p) ≤ (1+ε)*M := by
  filter_upwards [he,(weighted_limit r).eventually (gt_mem_nhds
    (show (1:ℝ) < 1+ε by linarith))] with K heK hk
  filter_upwards [(fixed_limit r K (e K) heK).eventually (gt_mem_nhds
    (show slack K * total r K < 1+ε from hk))] with n hn
  intro M hM
  have h := mul_le_mul_of_nonneg_right (le_of_lt hn) hM
  rw [sum_mul] at h
  exact le_trans (le_of_eq (sum_congr rfl fun p _ => mul_right_comm _ _ _)) h

#print axioms slack_limit
#print axioms weighted_limit
#print axioms weighted
#print axioms fixed_limit
#print axioms iterated
end Dasef.Partition
