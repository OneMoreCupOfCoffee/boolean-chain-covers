import Pinned
import Projection
import WordMarks
import Mathlib.Data.Fintype.EquivFin

/-!
# From a pinned schedule and a physical word to coordinate sites

The fixed division of physical sites records the marker cut and residue,
the group and subblock, or unused space. Only a scheduled subblock can be
active. In every region the target determines which letters can change.
-/

noncomputable section
namespace Dasef.Layout
open Words Designation
open scoped Classical

variable {Ω I G R A X Y : Type} {r : ℕ}

abbrev Tag (r : ℕ) (A : Type) := Fin r × A
abbrev Region (r : ℕ) (A G R : Type) := Tag r A ⊕ (G × R) ⊕ Unit

/-- The physical assignment is independent of the target word. -/
structure Plan (Ω I G R A : Type) (r : ℕ) where
  region : Ω → Region r A G R
  block : I ↪ G × R
  cut : I → Fin r
  target : Ω → Letter r

variable {M : Y ⊕ X → Type}

/-- A slot index consists of a pinned or free slot and one of its members.
The embedding allows any reindexing by the cut and its band. -/
def scheduled (region : Ω → Region r A G R) (cut : I → Fin r) (target : Ω → Letter r)
    (pinned : Y ↪ G) (free : X ↪ Pinned.Free pinned)
    (inside : ∀ s, M s ↪ R) (member : I ↪ Σ s, M s) : Plan Ω I G R A r where
  region := region
  block := member.trans (Projection.place (M := M) (Pinned.extend pinned free, inside))
  cut := cut
  target := target

theorem scheduled_block (region : Ω → Region r A G R) (cut : I → Fin r)
    (target : Ω → Letter r) (pinned : Y ↪ G) (free : X ↪ Pinned.Free pinned)
    (inside : ∀ s, M s ↪ R) (member : I ↪ Σ s, M s) (i : I) :
    (scheduled region cut target pinned free inside member).block i =
      (Pinned.extend pinned free (member i).1, inside (member i).1 (member i).2) := rfl

namespace Plan

variable (d : Plan Ω I G R A r)

def marker (z : Tag r A) (x : Ω) : Prop :=
  d.region x = .inl z ∧ (d.target x = left z.1 ∨ d.target x = right z.1)

def main (i : I) (x : Ω) : Prop :=
  d.region x = .inr (.inl (d.block i)) ∧
    (d.target x = left (d.cut i) ∨ d.target x = right (d.cut i))

abbrev Frozen := {x : Ω // (∀ z, ¬ d.marker z x) ∧ (∀ i, ¬ d.main i x)}

def residue (x : Ω) : Option (Tag r A) :=
  match d.region x with
  | .inl z => some z
  | .inr _ => none

theorem marker_unique {z z' : Tag r A} {x : Ω} (h : d.marker z x) (h' : d.marker z' x) :
    z = z' := Sum.inl.inj (h.1.symm.trans h'.1)

theorem main_unique {i i' : I} {x : Ω} (h : d.main i x) (h' : d.main i' x) :
    i = i' := d.block.injective (Sum.inl.inj (Sum.inr.inj (h.1.symm.trans h'.1)))

theorem disjoint {z : Tag r A} {i : I} {x : Ω} (h : d.marker z x) (h' : d.main i x) :
    False := by cases h.1.symm.trans h'.1

variable [Fintype Ω]

def mf (z : Tag r A) := Fintype.card {x // d.marker z x}
def bf (i : I) := Fintype.card {x // d.main i x}

variable {n : Tag r A → ℕ} {k : I → ℕ}
    (hm : ∀ z, d.mf z = n z) (hb : ∀ i, d.bf i = k i)

def markerSite (z : Tag r A) : Fin (n z) ≃ {x // d.marker z x} :=
  (Fintype.equivFinOfCardEq (hm z)).symm

def blockSite (i : I) : Fin (k i) ≃ {x // d.main i x} :=
  (Fintype.equivFinOfCardEq (hb i)).symm

abbrev Coordinates (n : Tag r A → ℕ) (k : I → ℕ) :=
  (Σ z, Fin (n z)) ⊕ (Σ i, Fin (k i)) ⊕ d.Frozen

private def physical : d.Coordinates n k → Ω
  | .inl ⟨z,t⟩ => (d.markerSite hm z t).val
  | .inr (.inl ⟨i,t⟩) => (d.blockSite hb i t).val
  | .inr (.inr x) => x.val

private theorem one_to_one : Function.Injective (d.physical hm hb) := by
  rintro (⟨z,s⟩ | ⟨i,s⟩ | x) (⟨w,t⟩ | ⟨j,t⟩ | y) h <;> simp only [physical] at h
  · have e := d.marker_unique (d.markerSite hm z s).property
      (h.symm ▸ (d.markerSite hm w t).property : d.marker w (d.markerSite hm z s).val)
    subst w
    rw [(d.markerSite hm z).injective (Subtype.ext h)]
  · exact (d.disjoint (d.markerSite hm z s).property (h.symm ▸ (d.blockSite hb j t).property)).elim
  · exact (y.property.1 z (h ▸ (d.markerSite hm z s).property)).elim
  · exact (d.disjoint (d.markerSite hm w t).property (h ▸ (d.blockSite hb i s).property)).elim
  · have e := d.main_unique (d.blockSite hb i s).property
      (h.symm ▸ (d.blockSite hb j t).property : d.main j (d.blockSite hb i s).val)
    subst j
    rw [(d.blockSite hb i).injective (Subtype.ext h)]
  · exact (y.property.2 i (h ▸ (d.blockSite hb i s).property)).elim
  · exact (x.property.1 w (h.symm ▸ (d.markerSite hm w t).property)).elim
  · exact (x.property.2 j (h.symm ▸ (d.blockSite hb j t).property)).elim
  · rw [show x = y from Subtype.ext h]

private theorem covers : Function.Surjective (d.physical hm hb) := by
  intro x
  by_cases h : ∃ z, d.marker z x
  · obtain ⟨z,hz⟩ := h
    refine ⟨.inl ⟨z,(d.markerSite hm z).symm ⟨x,hz⟩⟩, ?_⟩
    simp only [physical, Equiv.apply_symm_apply]
  by_cases h' : ∃ i, d.main i x
  · obtain ⟨i,hi⟩ := h'
    refine ⟨.inr (.inl ⟨i,(d.blockSite hb i).symm ⟨x,hi⟩⟩), ?_⟩
    simp only [physical, Equiv.apply_symm_apply]
  exact ⟨.inr (.inr ⟨x,not_exists.mp h,not_exists.mp h'⟩), rfl⟩

/-- Enumerate all physical sites exactly once. Both types of free coordinates
can be empty. In particular use reflexivity for both size arguments to
obtain the equivalence at the cardinalities determined by the target. -/
def label : Ω ≃ d.Coordinates n k :=
  (Equiv.ofBijective (d.physical hm hb) ⟨d.one_to_one hm hb, d.covers hm hb⟩).symm

theorem marker_iff (z : Tag r A) (x : Ω) :
    d.marker z x ↔ ∃ t, d.label hm hb x = .inl ⟨z,t⟩ := by
  constructor
  · intro h
    refine ⟨(d.markerSite hm z).symm ⟨x,h⟩, (d.label hm hb).eq_symm_apply.mp ?_⟩
    exact (congrArg Subtype.val ((d.markerSite hm z).apply_symm_apply ⟨x,h⟩)).symm
  · rintro ⟨t,ht⟩
    rw [(d.label hm hb).eq_symm_apply.mpr ht]
    exact (d.markerSite hm z t).property

theorem main_iff (i : I) (x : Ω) :
    d.main i x ↔ ∃ t, d.label hm hb x = .inr (.inl ⟨i,t⟩) := by
  constructor
  · intro h
    refine ⟨(d.blockSite hb i).symm ⟨x,h⟩, (d.label hm hb).eq_symm_apply.mp ?_⟩
    exact (congrArg Subtype.val ((d.blockSite hb i).apply_symm_apply ⟨x,h⟩)).symm
  · rintro ⟨t,ht⟩
    rw [(d.label hm hb).eq_symm_apply.mpr ht]
    exact (d.blockSite hb i t).property

theorem frozen_iff (x : Ω) :
    ((∀ z, ¬ d.marker z x) ∧ (∀ i, ¬ d.main i x)) ↔
      ∃ y : d.Frozen, d.label hm hb x = .inr (.inr y) := by
  constructor
  · intro h
    exact ⟨⟨x,h⟩, (d.label hm hb).eq_symm_apply.mp rfl⟩
  · rintro ⟨y,hy⟩
    rw [(d.label hm hb).eq_symm_apply.mpr hy]
    exact y.property

variable {m : Tag r A → Marker} {p : I → Block}
    (hm' : ∀ z, d.mf z = (m z).f) (hb' : ∀ i, d.bf i = (p i).f)

def atlas : Atlas Ω d.Frozen r A m p where
  label := d.label hm' hb'
  tag := id
  cut := d.cut
  frozen x := d.target x.val
  residue x := d.residue x.val

theorem target_matches : (d.atlas hm' hb').matchesWord d.target :=
  ⟨fun z t => (d.markerSite hm' z t).property.2,
   fun i t => (d.blockSite hb' i t).property.2, fun _ => rfl⟩

theorem residue_preserved (x : Ω) :
    d.residue x = (d.atlas hm' hb').location ((d.atlas hm' hb').label x) := by
  obtain ⟨s,rfl⟩ := (d.atlas hm' hb').label.symm.surjective x
  rw [Equiv.apply_symm_apply]
  rcases s with ⟨z,t⟩ | ⟨i,t⟩ | y
  · change d.residue (d.markerSite hm' z t).val = some z
    rw [residue, (d.markerSite hm' z t).property.1]
  · change d.residue (d.blockSite hb' i t).val = none
    rw [residue, (d.blockSite hb' i t).property.1]
  · rfl

/-- Equality with the statistic of the physical word holds even when
the starting word disagrees with the target on the frozen sites. -/
theorem observe_eq [AddCommGroup A] (u : Ω → Letter r) :
    (d.atlas hm' hb').observe u = ∑ x, contribution (d.residue x) (u x) := by
  simp only [Atlas.observe, d.residue_preserved hm' hb']

#print axioms Dasef.Layout.scheduled_block
#print axioms marker_unique
#print axioms main_unique
#print axioms disjoint
#print axioms marker_iff
#print axioms main_iff
#print axioms frozen_iff
#print axioms target_matches
#print axioms residue_preserved
#print axioms observe_eq
end Plan
end Dasef.Layout
