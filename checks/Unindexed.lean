import Question
import Mathlib.Data.Finset.Sort

/- A chain with r members can be supplied as a finite set or as a strictly
increasing list. Check equivalence for every prospective covering family,
before minimizing or taking any limit. -/
namespace Review
open Filter
open scoped Topology

theorem coverage_iff {r n : ℕ} (family : Finset (Finset (Finset (Fin n)))) :
    (∀ flag : Fin r → Finset (Fin n), StrictMono flag →
      ∃ chain ∈ family, ∀ j, flag j ∈ chain) ↔
    (∀ P : Finset (Finset (Fin n)), P.card = r →
      (∀ A ∈ P, ∀ B ∈ P, A ⊆ B ∨ B ⊆ A) →
      ∃ chain ∈ family, P ⊆ chain) := by
  constructor
  · intro h P hP comp
    -- A size occurs at most once in P. List the sizes in increasing order.
    have inj : Set.InjOn Finset.card (↑P : Set (Finset (Fin n))) := by
      intro A hA B hB eq
      rcases comp A hA B hB with hab | hba
      · exact Finset.eq_of_subset_of_card_le hab eq.ge
      · exact (Finset.eq_of_subset_of_card_le hba eq.le).symm
    let sizes := P.image Finset.card
    have count : sizes.card = r := (Finset.card_image_iff.mpr inj).trans hP
    have pick : ∀ i : Fin r, ∃ A ∈ P, A.card = sizes.orderEmbOfFin count i :=
      fun i => Finset.mem_image.mp (sizes.orderEmbOfFin_mem count i)
    let f := fun i => Classical.choose (pick i)
    have hf (i) : f i ∈ P ∧ (f i).card = sizes.orderEmbOfFin count i :=
      Classical.choose_spec (pick i)
    have increasing : StrictMono f := by
      intro i j hij
      have lt : (f i).card < (f j).card := by
        rw [(hf i).2, (hf j).2]
        exact (sizes.orderEmbOfFin count).strictMono hij
      have rev : ¬ f j ⊆ f i := fun sub => lt.not_ge (Finset.card_le_card sub)
      exact lt_of_le_not_ge ((comp _ (hf i).1 _ (hf j).1).resolve_right rev) rev
    -- The image is contained in P and has all r elements.
    have full : Finset.univ.image f = P := by
      apply Finset.eq_of_subset_of_card_le
      · intro A hA
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
        exact (hf i).1
      · rw [Finset.card_image_of_injective _ increasing.injective, Finset.card_univ,
            Fintype.card_fin, hP]
    obtain ⟨C, hC, hit⟩ := h f increasing
    refine ⟨C, hC, ?_⟩
    rw [← full]
    exact Finset.image_subset_iff.mpr fun i _ => hit i
  · intro h f hf
    -- Forget the indexing. Strictness prevents any loss of cardinality.
    have count : (Finset.univ.image f).card = r := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    have comp : ∀ A ∈ Finset.univ.image f, ∀ B ∈ Finset.univ.image f, A ⊆ B ∨ B ⊆ A := by
      intro A hA B hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      exact (le_total i j).imp (fun le => hf.monotone le) (fun le => hf.monotone le)
    obtain ⟨C, hC, hit⟩ := h _ count comp
    exact ⟨C, hC, fun i => hit (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩

noncomputable def unindexedSize (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ family : Finset (Finset (Finset (Fin n))),
    (∀ chain ∈ family, ∀ A ∈ chain, ∀ B ∈ chain, A ⊆ B ∨ B ⊆ A) ∧
    (∀ P : Finset (Finset (Fin n)), P.card = r →
      (∀ A ∈ P, ∀ B ∈ P, A ⊆ B ∨ B ⊆ A) →
      ∃ chain ∈ family, P ⊆ chain) ∧ family.card = k}

theorem unindexed_eq (r n : ℕ) : unindexedSize r n = coverSize r n := by
  unfold unindexedSize coverSize
  simp only [coverage_iff]

def unindexedQuestion : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun n : ℕ => (unindexedSize r n : ℝ) / (largestLayer r n : ℝ)) atTop (𝓝 1)

theorem unindexed_iff : unindexedQuestion ↔ question := by
  unfold unindexedQuestion question
  simp only [unindexed_eq]

#print axioms coverage_iff
#print axioms unindexed_eq
#print axioms unindexed_iff

end Review
