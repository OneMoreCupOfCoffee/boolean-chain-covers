import Outer
import FlagLimitChains
import FlagDenominator

/-! Fixed-length chains in the Boolean lattice.

Nagy and Patkós, Chain Covers in the Boolean Lattice,
arXiv:2606.29385v2, Question 4.1, first regime.

The numerator minimizes over arbitrary families of chains, each
covering a flag only when it contains every member simultaneously.
The denominator maximizes over compositions with positive internal
parts and unrestricted endpoints. The length r stays fixed. -/
namespace Dasef.FlagLimit
open Filter
open scoped Topology

theorem balanced_ratio (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n => (chainMinimum r n : ℝ) / Balance.coefficient r n) atTop (𝓝 1) :=
  chain_ratio (Outer.all_flags hr)

theorem internal_ratio (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n => (minimum r n : ℝ) / Balance.coefficient r n) atTop (𝓝 1) :=
  ratio (Outer.all_flags hr)

theorem question_4_1 (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n => (chainMinimum r n : ℝ) / largest r n) atTop (𝓝 1) := by
  refine (balanced_ratio r (by omega)).congr' ?_
  filter_upwards [eventually_ge_atTop (r+1)] with n hn
  rw [largest_eq r n hn]

#print axioms balanced_ratio
#print axioms internal_ratio
#print axioms question_4_1
end Dasef.FlagLimit
