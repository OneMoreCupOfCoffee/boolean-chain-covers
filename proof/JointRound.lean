import JointFinal
import PartitionBudget

/-! Apply a finite rounding guarantee separately to each partition
at fixed K. The rounded outcome labels are sent to actual permutations. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

open Filter Topology
open scoped Dasef.Partition

theorem larger {Ω V : Type} [Fintype Ω] [Fintype V] {D κ κ' : ℝ} {s : ℕ}
    {μ : Ω → ℝ} {I : Ω → V → Prop} (h : Fractional s D κ μ I) (he : κ ≤ κ') :
    Fractional s D κ' μ I :=
  ⟨h.pos,h.nonneg,h.norm,h.size,h.single,fun u v hne =>
    (h.pair u v hne).trans (mul_le_mul_of_nonneg_right he (one_div_pos.mpr h.pos).le)⟩

set_option maxHeartbeats 650000 in
theorem cover {δ κ : ℝ} (h : Pack F c δ) (he : coefficient r K n ≤ κ)
    (hR : Rounds (K ^ Partition.degree c) δ κ) : Central.CoverAt F δ c := by
  obtain ⟨Q,ν,hf,hw⟩ := h
  obtain ⟨X,hX,hv⟩ := hR (larger hf he)
  choose π hπ using hw
  refine ⟨X.image π,?_,?_⟩
  · have hh : ((X.image π).card:ℝ) ≤ X.card := Nat.cast_le.mpr card_image_le
    refine (hh.trans hX).trans_eq ?_
    unfold budget
    ring
  intro a ha hc
  let v : Node F c := ⟨a,ha,hc⟩
  obtain ⟨w,hmem,hh⟩ := hv v
  exact ⟨π w,mem_image_of_mem π hmem,hπ w v hh⟩

theorem thresholds (hR : Rounding) (r K : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Setoid (Fin r), ∃ κ,
      coefficient r K n ≤ κ ∧ Rounds (K ^ Partition.degree c) δ κ := by
  apply eventually_all.mpr
  intro c
  obtain ⟨κ,hk,hr⟩ := hR (K ^ Partition.degree c) δ hd
  filter_upwards [(coefficient_limit r K).eventually (gt_mem_nhds hk)] with n hn
  exact ⟨κ,le_of_lt hn,hr⟩

#print axioms larger
#print axioms cover
#print axioms thresholds
end Dasef.Joint
