import JointMarkPrepare
import CentralFinal

/-! The same certificate and normalized marginal estimates as in the
central construction, now retaining the marker capacity of its layout. -/
noncomputable section
namespace Dasef.Joint
open Filter Finset Corner Words Chains Gross Envelope Central
open scoped Classical
variable {r : ℕ} {T : ℝ}

theorem with_stock {δ : ℝ} (hr : 0 < r) (hT : 0 < T) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ k : NeZero K, ∃ h : NeZero (Stamp.modulus r K n),
        letI := k; letI := h
        ∃ p : Prepared r K n T (δ/3), ∃ F : ∀ t, Family p t, ∃ P, stock p ∧ Estimate F δ P := by
  filter_upwards [prepare_stock hr hT (show 0 < δ/3 by positivity),eventually_gt_atTop 0]
    with K h hk
  filter_upwards [h,Drift.exists_margins hk hT r,eventual_length hk hT] with n h hm hl
  obtain ⟨I,p,hp⟩ := h
  let : NeZero K := ⟨hk.ne'⟩
  let F := fun t => Classical.choice (make p t hm.2)
  obtain ⟨P,hP⟩ := assemble F hd (by linarith) (by linarith) (by omega)
  exact ⟨inferInstance,I,p,F,P,hp,upgrade F hP⟩

#print axioms with_stock
end Dasef.Joint
