import Support
import Concentration

/-! # Typical state mass for the exact finite transport law -/

noncomputable section
namespace Dasef.Typical
open Finset Real Layers

variable {I Q : Type} [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q]
  (size : Option I → ℕ) (m : Q → ℕ)

/-- Exact conditional means for ordinary cells, the special row and fixed margins. -/
def centerState : Geometry.Index I Q Q → ℝ :=
  Sum.elim (fun iq => Concentration.center size m (some iq.1) iq.2)
    (Sum.elim (fun q => Concentration.center size m none q) (fun q => m q))

omit [DecidableEq I] [DecidableEq Q] [Fintype Q] in
theorem within (T : Option I → Q → ℕ) {u : ℝ} (hu : 0 < u)
    (ht : ¬ ∃ b q, u ≤ |(T b q : ℝ) - Concentration.center size m b q|) :
    ∀ j, |(TableMass.counts m T j : ℝ) - centerState size m j| ≤ u := by
  have h (b q) : |(T b q : ℝ) - Concentration.center size m b q| ≤ u :=
    le_of_lt (lt_of_not_ge fun hn => ht ⟨b,q,hn⟩)
  rintro (⟨i,q⟩ | q | q)
  · simpa [TableMass.counts, centerState] using h (some i) q
  · simpa [TableMass.counts, centerState] using h none q
  · simp [TableMass.counts, centerState, hu.le]

/-- The probability of the simultaneous coordinate box is bounded below under
the actual law of the table at these margins. -/
theorem mass (hm : ∑ q, m q = ∑ b, size b) {u : ℝ} (hu : 0 < u) :
    1 - (Fintype.card Q : ℝ) * ↑(∑ b, size b : ℕ) / u^2 ≤
      ∑ x ∈ (Support.states size m).filter
        (fun x => ∀ j, |(x j : ℝ) - centerState size m j| ≤ u),
        exp (-Curvature.potential (TableMass.offset size) Geometry.sign x) := by
  let P := fun T : Option I → Q → ℕ => ∃ b q, u ≤ |(T b q : ℝ) - Concentration.center size m b q|
  let D := (tables size m).filter (fun T => ¬P T)
  have partition := sum_filter_add_sum_filter_not (tables size m) P (weight m)
  rw [Layers.normalized size m hm] at partition
  have hs : 1 - (Fintype.card Q : ℝ) * ↑(∑ b, size b : ℕ) / u^2 ≤ ∑ T ∈ D, weight m T := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact partition.ge.trans (add_le_add_left (Concentration.table_tail m size hm hu) _)
  calc
    _ ≤ ∑ T ∈ D, weight m T := hs
    _ = ∑ x ∈ D.image (TableMass.counts m),
        exp (-Curvature.potential (TableMass.offset size) Geometry.sign x) := by
      rw [sum_image (Support.counts_injective (I := I) m).injOn]
      exact sum_congr rfl fun T hT =>
        (TableMass.exp_mass size m T ((mem_tables _ _ _).mp (mem_filter.mp hT).1)).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
      intro x hx
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
      obtain ⟨h,ht⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨mem_image_of_mem _ h, within size m T hu ht⟩

#print axioms within
#print axioms mass

end Dasef.Typical
