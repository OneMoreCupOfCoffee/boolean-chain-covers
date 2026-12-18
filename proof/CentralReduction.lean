import CentralRound
import CentralFinal
import PartitionBudget

/-! A sufficient condition for the proposed upper bound, with the two
unproved cover inputs kept explicit. -/
noncomputable section
namespace Dasef.Central
open Filter Gross
open scoped Classical

def Remaining (r : ℕ) (δ : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ [NeZero K] [NeZero (Stamp.modulus r K n)]
      (p : Prepared r K n T (δ/3)) (F : ∀ t, Family p t) (P : Perms n),
        Estimate F δ P → Outside p δ ∧ ∀ c, CoverAt F δ c

theorem reduction {r : ℕ} (hr : 0 < r) {γ : ℝ} (hg : 0 < γ)
    (h : Remaining r (Partition.allowance γ)) :
    ∀ᶠ n : ℕ in atTop, Target r n γ := by
  obtain ⟨T,hT,h⟩ := h
  have hc := central hr hT (Partition.allowance_pos hg) (Partition.allowance_lt_one γ).le
  obtain ⟨K,⟨he,hc⟩,hb⟩ := ((h.and hc).and (Partition.budget r hg)).exists
  filter_upwards [he,hc] with n he hn
  obtain ⟨k,i,p,F,P,hP⟩ := hn
  obtain ⟨hout,hcover⟩ := @he k i p F P hP
  exact finish F hP.toCertificate hout hcover (hb p.s.M p.s.pos.le)

#print axioms reduction
end Dasef.Central
