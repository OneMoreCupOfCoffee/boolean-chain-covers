import ChainCube
import Designation
import Mathlib.Data.Fintype.EquivFin

/-! # Cutting symmetric chains down to an arbitrary feasible band

The pivot is the floor of the middle rank, clamped to the band. A chain
touching the band has exactly one pivot member. This lets us index the
surviving chains by the pivot sets, without counting any unused labels.
-/

noncomputable section
namespace Dasef.Chains

open Finset Designation

structure Band where
  f : ℕ
  k : ℕ
  w : ℕ
  feasible : k + w ≤ f

namespace Band

variable (b : Band)

def pivot : ℕ := max b.k (min (b.k + b.w) (b.f / 2))

def count : ℕ := b.f.choose b.pivot

theorem pivot_band : b.k ≤ b.pivot ∧ b.pivot ≤ b.k + b.w := by
  unfold pivot
  omega

theorem count_pos : 0 < b.count :=
  Nat.choose_pos (b.pivot_band.2.trans b.feasible)

/-- Every symmetric rank interval meeting the band contains the pivot. -/
theorem reaches {r l : ℕ} (h : b.k ≤ r ∧ r ≤ b.k + b.w) (hl : l ≤ r ∧ r + l ≤ b.f) :
    l ≤ b.pivot ∧ b.pivot + l ≤ b.f := by
  unfold pivot
  omega

abbrev cube : Finset (Fin b.f) := univ

theorem cube_card : b.cube.card = b.f := by simp [cube]

def canonical : SCD b.cube := Classical.choice (scd_exists b.cube)

def code : Fin b.count ≃ ↥(b.cube.powersetCard b.pivot) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_powersetCard, b.cube_card]
    rfl : Fintype.card ↥(b.cube.powersetCard b.pivot) = b.count)).symm

def anchor (d : Fin b.count) := (b.code d).val

theorem anchor_rank (d : Fin b.count) : (b.anchor d).card = b.pivot :=
  (mem_powersetCard.mp (b.code d).property).2

theorem anchor_injective : Function.Injective b.anchor := by
  intro i j h
  exact b.code.injective (Subtype.ext h)

theorem anchor_surj (X : Finset (Fin b.f)) (hX : X.card = b.pivot) :
    ∃ d, b.anchor d = X := by
  let Y : ↥(b.cube.powersetCard b.pivot) :=
    ⟨X, mem_powersetCard.mpr ⟨subset_univ _, hX⟩⟩
  exact ⟨b.code.symm Y, congrArg Subtype.val (b.code.apply_symm_apply Y)⟩

variable (D : SCD b.cube)

def label (d : Fin b.count) : D.Label := D.owner (b.anchor d)

theorem label_injective : Function.Injective (b.label D) := by
  intro i j h
  apply b.anchor_injective
  exact D.rank_unique (subset_univ _) (subset_univ _) h
    ((b.anchor_rank i).trans (b.anchor_rank j).symm)

theorem anchor_bounds (d : Fin b.count) :
    D.low (b.label D d) ≤ b.pivot ∧ b.pivot + D.low (b.label D d) ≤ b.f := by
  have h := D.bounds (b.anchor d) (subset_univ _)
  rw [b.anchor_rank,b.cube_card] at h
  exact h

theorem has_label (X : Finset (Fin b.f)) (h : b.k ≤ X.card ∧ X.card ≤ b.k + b.w) :
    ∃ d, b.label D d = D.owner X := by
  have hb := D.bounds X (subset_univ _)
  rw [b.cube_card] at hb
  have hp := b.reaches h hb
  obtain ⟨Y, _, hr, ho⟩ := D.level X (subset_univ _) b.pivot hp.1
    (by rw [b.cube_card]; exact hp.2)
  obtain ⟨d, hd⟩ := b.anchor_surj Y hr
  exact ⟨d, by rw [label, hd]; exact ho⟩

open scoped Classical in
/-- On the band, the owner is the index of the chain's pivot set. Values
off the band, when the old chain misses the pivot, can be arbitrary. -/
def owner (X : Finset (Fin b.f)) : Fin b.count :=
  if h : ∃ d, b.label D d = D.owner X then Classical.choose h else ⟨0, b.count_pos⟩

theorem owner_ok (X : Finset (Fin b.f)) (h : b.k ≤ X.card ∧ X.card ≤ b.k + b.w) :
    b.label D (b.owner D X) = D.owner X := by
  have he := b.has_label D X h
  rw [owner, dite_eq_left he]
  exact Classical.choose_spec he

theorem owner_iff (X Y : Finset (Fin b.f))
    (hX : b.k ≤ X.card ∧ X.card ≤ b.k + b.w) (hY : b.k ≤ Y.card ∧ Y.card ≤ b.k + b.w) :
    b.owner D X = b.owner D Y ↔ D.owner X = D.owner Y := by
  rw [← b.owner_ok D X hX, ← b.owner_ok D Y hY, (b.label_injective D).eq_iff]

theorem owner_anchor (d : Fin b.count) : b.owner D (b.anchor d) = d := by
  apply b.label_injective D
  exact b.owner_ok D _ (by rw [b.anchor_rank]; exact b.pivot_band)


def firstRank (d : Fin b.count) := max b.k (D.low (b.label D d))

def lastRank (d : Fin b.count) := min (b.k + b.w) (b.f - D.low (b.label D d))

theorem brackets (d : Fin b.count) :
    b.firstRank D d ≤ b.pivot ∧ b.pivot ≤ b.lastRank D d := by
  have hp := b.pivot_band
  have ha := b.anchor_bounds D d
  unfold firstRank lastRank
  omega

/-- There are no omitted ranks after the cut. -/
theorem occupied_rank_iff (d : Fin b.count) (t : ℕ) :
    (∃ X : Finset (Fin b.f), X.card = t ∧ b.k ≤ X.card ∧ X.card ≤ b.k + b.w ∧
        b.owner D X = d) ↔ b.firstRank D d ≤ t ∧ t ≤ b.lastRank D d := by
  unfold firstRank lastRank
  constructor
  · rintro ⟨X,hr,hl,hu,ho⟩
    have h := D.bounds X (subset_univ _)
    rw [b.cube_card, ← b.owner_ok D X ⟨hl,hu⟩, ho] at h
    omega
  · intro h
    have ha := b.anchor_bounds D d
    obtain ⟨X, _, hr, ho⟩ := D.level (b.anchor d) (subset_univ _) t
      (show D.low (b.label D d) ≤ t by omega)
      (by rw [b.cube_card]; change t + D.low (b.label D d) ≤ b.f; omega)
    have hb : b.k ≤ X.card ∧ X.card ≤ b.k + b.w := by omega
    refine ⟨X,hr,hb.1,hb.2,?_⟩
    apply b.label_injective D
    rw [b.owner_ok D X hb]
    exact ho

private theorem first_mem (d : Fin b.count) :
    ∃ X : Finset (Fin b.f), X.card = b.firstRank D d ∧ b.k ≤ X.card ∧
      X.card ≤ b.k + b.w ∧ b.owner D X = d :=
  (b.occupied_rank_iff D d _).mpr ⟨le_rfl, (b.brackets D d).1.trans (b.brackets D d).2⟩

private theorem last_mem (d : Fin b.count) :
    ∃ X : Finset (Fin b.f), X.card = b.lastRank D d ∧ b.k ≤ X.card ∧
      X.card ≤ b.k + b.w ∧ b.owner D X = d :=
  (b.occupied_rank_iff D d _).mpr ⟨(b.brackets D d).1.trans (b.brackets D d).2, le_rfl⟩

def first (d : Fin b.count) := Classical.choose (b.first_mem D d)

def last (d : Fin b.count) := Classical.choose (b.last_mem D d)

theorem first_spec (d : Fin b.count) :
    (b.first D d).card = b.firstRank D d ∧ b.k ≤ (b.first D d).card ∧
      (b.first D d).card ≤ b.k + b.w ∧ b.owner D (b.first D d) = d :=
  Classical.choose_spec (b.first_mem D d)

theorem last_spec (d : Fin b.count) :
    (b.last D d).card = b.lastRank D d ∧ b.k ≤ (b.last D d).card ∧
      (b.last D d).card ≤ b.k + b.w ∧ b.owner D (b.last D d) = d :=
  Classical.choose_spec (b.last_mem D d)

theorem spans (X : Finset (Fin b.f)) (hl : b.k ≤ X.card) (hu : X.card ≤ b.k + b.w) :
    b.first D (b.owner D X) ⊆ X ∧ X ⊆ b.last D (b.owner D X) := by
  let d := b.owner D X
  obtain ⟨r1, l1, u1, o1⟩ := b.first_spec D d
  obtain ⟨r2, l2, u2, o2⟩ := b.last_spec D d
  obtain ⟨le1, le2⟩ := (b.occupied_rank_iff D d X.card).mp ⟨X,rfl,hl,hu,rfl⟩
  constructor
  · exact D.nested _ (subset_univ _) _ (subset_univ _)
      ((b.owner_iff D _ _ ⟨l1,u1⟩ ⟨hl,hu⟩).mp o1) (r1.le.trans le1)
  · exact D.nested _ (subset_univ _) _ (subset_univ _)
      ((b.owner_iff D _ _ ⟨hl,hu⟩ ⟨l2,u2⟩).mp o2.symm) (le2.trans r2.ge)


theorem consecutive (X Y : Finset (Fin b.f)) (hl : b.k ≤ X.card) (hu : Y.card ≤ b.k+b.w)
    (h : b.owner D X = b.owner D Y) (hr : Y.card = X.card + 1) :
    ∃ i, i ∉ X ∧ Y = insert i X := by
  obtain ⟨i, _, hi⟩ := D.adjacent (subset_univ _) (subset_univ _)
    ((b.owner_iff D X Y ⟨hl, by omega⟩ ⟨by omega,hu⟩).mp h) hr
  exact ⟨i,hi⟩

/-- A complete input to the designation law. The request does not enter
the construction of the chains or the choice of their endpoints. -/
def block (request : Request b.f b.count) : Block where
  f := b.f
  k := b.k
  w := b.w
  c := b.count
  feasible := b.feasible
  owner := b.owner D
  comparable X Y hl hu hl' hu' h := by
    have ho := (b.owner_iff D X Y ⟨hl,hu⟩ ⟨hl',hu'⟩).mp h
    rcases le_total X.card Y.card with hxy | hyx
    · exact Or.inl (D.nested X (subset_univ _) Y (subset_univ _) ho hxy)
    · exact Or.inr (D.nested Y (subset_univ _) X (subset_univ _) ho.symm hyx)
  pivot := b.pivot
  band := b.pivot_band
  cross d := ⟨b.anchor d, b.anchor_rank d, b.owner_anchor D d⟩
  first := b.first D
  last := b.last D
  first_ok d := ⟨(b.first_spec D d).2.1, (b.first_spec D d).2.2.2⟩
  last_ok d := (b.last_spec D d).2.2
  spans := b.spans D
  request := request

theorem block_exists (request : Request b.f b.count) :
    ∃ p : Block, p.f = b.f ∧ p.k = b.k ∧ p.w = b.w ∧ p.c = b.count ∧ p.pivot = b.pivot :=
  ⟨b.block b.canonical request, rfl, rfl, rfl, rfl, rfl⟩

/-- The maximum rank size is attained at the common pivot. -/
theorem maximum :
    b.f.choose b.pivot = b.count ∧
      ∀ t, b.k ≤ t → t ≤ b.k + b.w → b.f.choose t ≤ b.count :=
  (b.block b.canonical (.earlier ∅)).chain_count

open scoped Classical in
/-- The number of distinct original labels meeting the band. This is an
actual image count, independent of extra unused values of the label type. -/
theorem meeting_count :
    (((b.cube.powerset.filter (fun X => b.k ≤ X.card ∧ X.card ≤ b.k + b.w)).image
      D.owner).card) = b.count := by
  have he :
      (b.cube.powerset.filter (fun X => b.k ≤ X.card ∧ X.card ≤ b.k + b.w)).image
        D.owner = univ.image (b.label D) := by
    ext a
    constructor
    · intro h
      obtain ⟨X,hX,rfl⟩ := mem_image.mp h
      obtain ⟨d,hd⟩ := b.has_label D X (mem_filter.mp hX).2
      exact mem_image.mpr ⟨d,mem_univ _,hd⟩
    · intro h
      obtain ⟨d,_,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨b.anchor d,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩,rfl⟩
      rw [b.anchor_rank]
      exact b.pivot_band
  rw [he,card_image_of_injective _ (b.label_injective D),card_univ,Fintype.card_fin]

#print axioms pivot_band
#print axioms count_pos
#print axioms reaches
#print axioms cube_card
#print axioms anchor_rank
#print axioms anchor_injective
#print axioms anchor_surj
#print axioms label_injective
#print axioms anchor_bounds
#print axioms has_label
#print axioms owner_ok
#print axioms owner_iff
#print axioms owner_anchor
#print axioms brackets
#print axioms occupied_rank_iff
#print axioms first_spec
#print axioms last_spec
#print axioms spans
#print axioms consecutive
#print axioms block_exists
#print axioms maximum
#print axioms meeting_count

end Band
end Dasef.Chains
