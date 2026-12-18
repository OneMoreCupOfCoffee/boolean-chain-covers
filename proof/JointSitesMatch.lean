import Layout

/-! Matching an atlas preserves exactly the two families of active
predicates, as well as the actual letter at every frozen position. -/
noncomputable section
namespace Dasef.Joint
open Layout Words Designation
open scoped Classical

variable {Ω I G R A : Type} {r : ℕ}

def retarget (d : Plan Ω I G R A r) (y : Ω → Letter r) : Plan Ω I G R A r :=
  {d with target := y}

structure Compatible (d : Plan Ω I G R A r) (y : Ω → Letter r) : Prop where
  marker : d.marker = (retarget d y).marker
  main : d.main = (retarget d y).main
  frozen : ∀ x : d.Frozen, y x.val = d.target x.val

variable {d : Plan Ω I G R A r} {y : Ω → Letter r}

theorem of_parts
    (hm : ∀ z x, d.marker z x → (retarget d y).marker z x)
    (hb : ∀ i x, d.main i x → (retarget d y).main i x)
    (hf : ∀ x : d.Frozen, y x.val = d.target x.val) : Compatible d y := by
  have cases_at (x : Ω) : (∃ z, d.marker z x) ∨ (∃ i, d.main i x) ∨ y x = d.target x := by
    by_cases h : ∃ z, d.marker z x
    · exact Or.inl h
    by_cases k : ∃ i, d.main i x
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr (hf ⟨x,not_exists.mp h,not_exists.mp k⟩))
  refine ⟨?_,?_,hf⟩
  · funext z x
    apply propext
    refine ⟨hm z x,fun hx => ?_⟩
    rcases cases_at x with ⟨u,hu⟩|⟨i,hi⟩|he
    · rw [(retarget d y).marker_unique hx (hm u x hu)]
      exact hu
    · exact ((retarget d y).disjoint hx (hb i x hi)).elim
    · exact ⟨hx.1,by rw [← he]; exact hx.2⟩
  · funext i x
    apply propext
    refine ⟨hb i x,fun hx => ?_⟩
    rcases cases_at x with ⟨z,hz⟩|⟨j,hj⟩|he
    · exact ((retarget d y).disjoint (hm z x hz) hx).elim
    · rw [(retarget d y).main_unique hx (hb j x hj)]
      exact hj
    · exact ⟨hx.1,by rw [← he]; exact hx.2⟩

variable [Fintype Ω] {m : Tag r A → Marker} {p : I → Block}
    {hm : ∀ z, d.mf z = (m z).f} {hb : ∀ i, d.bf i = (p i).f}

theorem atlas_compatible (h : (d.atlas hm hb).matchesWord y) : Compatible d y := by
  refine of_parts ?_ ?_ (fun x => h.2.2 x)
  · intro z x hx
    obtain ⟨u,hu⟩ := (d.markerSite hm z).surjective ⟨x,hx⟩
    have hh := h.1 z u
    change y (d.markerSite hm z u).val = left z.1 ∨
      y (d.markerSite hm z u).val = right z.1 at hh
    rw [hu] at hh
    exact ⟨hx.1,hh⟩
  · intro i x hx
    obtain ⟨u,hu⟩ := (d.blockSite hb i).surjective ⟨x,hx⟩
    have hh := h.2.1 i u
    change y (d.blockSite hb i u).val = left (d.cut i) ∨
      y (d.blockSite hb i u).val = right (d.cut i) at hh
    rw [hu] at hh
    exact ⟨hx.1,hh⟩

theorem Compatible.matches (e : Compatible d y) (hm : ∀ z, d.mf z = (m z).f)
    (hb : ∀ i, d.bf i = (p i).f) : (d.atlas hm hb).matchesWord y := by
  refine ⟨?_,?_,e.frozen⟩
  · intro z u
    have hh := (d.markerSite hm z u).property
    have hx := Eq.mp (congrFun (congrFun e.marker z) (d.markerSite hm z u).val) hh
    exact hx.2
  · intro i u
    have hh := (d.blockSite hb i u).property
    have hx := Eq.mp (congrFun (congrFun e.main i) (d.blockSite hb i u).val) hh
    exact hx.2

#print axioms of_parts
#print axioms atlas_compatible
#print axioms Compatible.matches
end Dasef.Joint
