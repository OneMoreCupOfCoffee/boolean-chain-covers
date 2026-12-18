import JointSitesView

/-! Read back any compatible physical word from both arrays of local
subsets and the frozen part of its reference plan. -/
noncomputable section
namespace Dasef.Joint
open Layout Words

variable {Ω I G R A : Type} {r : ℕ} [Fintype Ω]
    {d : Plan Ω I G R A r} {x y : Ω → Letter r}

theorem Compatible.marker_letter (e : Compatible d x) (z : Tag r A) (u : Fin (d.mf z)) :
    x (marker_pos d z u) = chooseLetter z.1 (markView d x z) u := by
  have hp : d.marker z (marker_pos d z u) :=
    (d.markerSite (n := d.mf) (fun _ => rfl) z u).property
  have hh := Eq.mp (congrFun (congrFun e.marker z) (marker_pos d z u)) hp
  exact (choose_decode z.1 (fun k => x (marker_pos d z k)) u hh.2).symm

theorem Compatible.main_letter (e : Compatible d x) (i : I) (u : Fin (d.bf i)) :
    x (block_pos d i u) = chooseLetter (d.cut i) (mainView d x i) u := by
  have hp : d.main i (block_pos d i u) :=
    (d.blockSite (k := d.bf) (fun _ => rfl) i u).property
  have hh := Eq.mp (congrFun (congrFun e.main i) (block_pos d i u)) hp
  exact (choose_decode (d.cut i) (fun k => x (block_pos d i k)) u hh.2).symm

theorem site_cases (d : Plan Ω I G R A r) (u : Ω) :
    (∃ z k, marker_pos d z k = u) ∨ (∃ i k, block_pos d i k = u) ∨
      ∃ f : d.Frozen, f.val = u := by
  obtain ⟨⟨z,k⟩|⟨i,k⟩|f,rfl⟩ :=
    (d.label (n := d.mf) (k := d.bf) (fun _ => rfl) (fun _ => rfl)).symm.surjective u
  · exact Or.inl ⟨z,k,rfl⟩
  · exact Or.inr (Or.inl ⟨i,k,rfl⟩)
  · exact Or.inr (Or.inr ⟨f,rfl⟩)

theorem view_unique (d : Plan Ω I G R A r) (hx : Compatible d x) (hy : Compatible d y)
    (hmain : mainView d x = mainView d y) (hmark : markView d x = markView d y) :
    x = y := by
  funext u
  rcases site_cases d u with ⟨z,k,rfl⟩|⟨i,k,rfl⟩|⟨f,rfl⟩
  · rw [hx.marker_letter,hy.marker_letter,hmark]
  · rw [hx.main_letter,hy.main_letter,hmain]
  · exact (hx.frozen f).trans (hy.frozen f).symm

#print axioms Compatible.marker_letter
#print axioms Compatible.main_letter
#print axioms site_cases
#print axioms view_unique
end Dasef.Joint
