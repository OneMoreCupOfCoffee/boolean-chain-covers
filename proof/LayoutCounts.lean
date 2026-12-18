import Layout

/-! # Letter counts in the coordinate representation -/

noncomputable section
namespace Dasef.Layout.Plan
open Words Designation Finset
open scoped Classical

variable {Ω I G R A : Type} {r : ℕ} [Fintype Ω]

private theorem count {N : ℕ} (p q : Ω → Prop) [DecidablePred q] (e : Fin N ≃ Subtype p)
    (f : Fin N → Prop) [DecidablePred f] (hf : ∀ t, f t ↔ q (e t).val)
    (hq : ∀ x, q x → p x) :
    (univ.filter f).card = (univ.filter q).card := by
  refine card_nbij (fun t => (e t).val) ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (hf t).mp (mem_filter.mp ht).2⟩
  · intro s _ t _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    have h := (mem_filter.mp hx).2
    obtain ⟨t,ht⟩ := e.surjective ⟨x,hq x h⟩
    refine ⟨t,mem_filter.mpr ⟨mem_univ _,(hf t).mpr ?_⟩,congrArg Subtype.val ht⟩
    rw [ht]
    exact h

variable (d : Plan Ω I G R A r)

theorem marker_size (z : Tag r A) :
    d.mf z = (univ.filter (d.marker z)).card := Fintype.card_subtype _

theorem block_size (i : I) :
    d.bf i = (univ.filter (d.main i)).card := Fintype.card_subtype _

variable (u v : Tag r A → ℕ)

/-- Read the marker target on exactly its two-letter sites. Earlier and
later update multiplicities are inputs to the finite experiment. -/
def marks (z : Tag r A) : Marker where
  f := d.mf z
  A := decode z.1 (fun t => d.target (d.markerSite (n := d.mf) (fun _ => rfl) z t).val)
  u := u z
  v := v z

theorem smaller (z : Tag r A) :
    (d.marks u v z).a =
      (univ.filter fun x => d.region x = .inl z ∧ d.target x = left z.1).card := by
  let e := d.markerSite (n := d.mf) (fun _ => rfl) z
  change (univ.filter fun t => d.target (e t).val = left z.1).card = _
  apply count (d.marker z) _ e
  · intro t
    exact ⟨fun h => ⟨(e t).property.1,h⟩,fun h => h.2⟩
  · exact fun _ h => ⟨h.1,.inl h.2⟩

theorem larger (z : Tag r A) :
    (d.marks u v z).b =
      (univ.filter fun x => d.region x = .inl z ∧ d.target x = right z.1).card := by
  let e := d.markerSite (n := d.mf) (fun _ => rfl) z
  let f := fun t => d.target (e t).val = left z.1
  have hs := card_filter_add_card_filter_not (s := univ) f
  rw [card_univ, Fintype.card_fin] at hs
  change d.mf z - (univ.filter f).card = _
  have heq : d.mf z - (univ.filter f).card = (univ.filter fun t => ¬ f t).card := by omega
  rw [heq]
  apply count (d.marker z) _ e
  · intro t
    constructor
    · intro h
      exact ⟨(e t).property.1,(e t).property.2.resolve_left h⟩
    · intro h h'
      exact distinct _ (Eq.trans (Eq.symm h') h.2)
  · exact fun _ h => ⟨h.1,.inr h.2⟩

variable {p : I → Block} (hb : ∀ i, d.bf i = (p i).f)

theorem read_marks :
    ((d.atlas (m := d.marks u v) (fun _ => rfl) hb).read d.target).1 =
      fun z => (d.marks u v z).A := rfl

theorem read_block {m : Tag r A → Marker} (hm : ∀ z, d.mf z = (m z).f) (i : I) :
    (((d.atlas hm hb).read d.target).2 i).card =
      (univ.filter fun x => d.region x = .inr (.inl (d.block i)) ∧
        d.target x = left (d.cut i)).card := by
  change (univ.filter fun t => d.target (d.blockSite hb i t).val = left (d.cut i)).card = _
  apply count (d.main i) _ (d.blockSite hb i)
  · intro t
    exact ⟨fun h => ⟨(d.blockSite hb i t).property.1,h⟩,fun h => h.2⟩
  · exact fun _ h => ⟨h.1,.inl h.2⟩

#print axioms marker_size
#print axioms block_size
#print axioms smaller
#print axioms larger
#print axioms read_marks
#print axioms read_block
end Dasef.Layout.Plan
