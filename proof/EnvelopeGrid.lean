import EnvelopeCell
import DriftExist

/-! Charge over the whole grid. The input probability may already be
applied uniformly, before choosing any marker-dependent exclusions. -/
noncomputable section
namespace Dasef.Envelope
open Filter Topology Real Finset Corner Words

def Grid (r K n : ℕ) (T ε : ℝ) : Prop :=
  (∃ start : Letter r → ℕ, baseAt T n start) ∧
  ∀ {Z : Type} (reg : LayoutMap n r K Z),
    (∀ j, (pool reg j).card = blockSize r (buckets K) n) →
    ∀ (M : ℝ), 0 < M → ∀ (family : ∀ t, Cell reg T t M)
      (start : Letter r → ℕ), baseAt T n start →
      (K:ℝ)^2 * (∑ t, charge (family t) start) ≤ ε * M

theorem grid_of_uniform {r : ℕ} {T ε : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hε : 0 < ε)
    (hu : ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Uniform r K n T ((1/(K:ℝ))^(3*r+3))) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Grid r K n T ε := by
  filter_upwards [hu,ready hr T,eventually_gt_atTop 0,
    (upper_limit r).eventually (gt_mem_nhds hε)] with K hK hrK hk hsmall
  filter_upwards [hK,hrK,Drift.exists_margins hk hT r] with n h hready he
  refine ⟨he.1,?_⟩
  intro Z reg hsize M hM family start hs
  have hp : 0 ≤ (1/(K:ℝ))^(3*r+3) := by positivity
  have hj : 0 ≤ (r:ℝ)^2 * (buckets K:ℝ) := by positivity
  refine (Corner.grid hk hready.ht hM hp le_rfl hj le_rfl
    (fun t => charge (family t) start)
    (fun t => cell_bound hr hT.le hready hsize h hp (family t) hs)).trans ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hsmall.le hM.le

#print axioms grid_of_uniform
end Dasef.Envelope
