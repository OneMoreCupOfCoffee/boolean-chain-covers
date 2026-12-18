import JointSitesEnum

/-! Read an arbitrary word in either plan, even a word which would not
match either atlas. The common site enumerations force the same readout. -/
noncomputable section
namespace Dasef.Joint
open Layout Words
variable {Ω I G R A : Type} {r : ℕ}

theorem Compatible.reverse {d : Plan Ω I G R A r} {y : Ω → Letter r} (e : Compatible d y) :
    Compatible (retarget d y) d.target := by
  refine ⟨e.marker.symm,e.main.symm,?_⟩
  intro x
  have h₁ (z) : ¬ d.marker z x.val := fun hx =>
    x.property.1 z (Eq.mp (congrFun (congrFun e.marker z) x.val) hx)
  have h₂ (i) : ¬ d.main i x.val := fun hx =>
    x.property.2 i (Eq.mp (congrFun (congrFun e.main i) x.val) hx)
  exact (e.frozen ⟨x.val,h₁,h₂⟩).symm

variable [Fintype Ω]

def mainView (d : Plan Ω I G R A r) (x : Ω → Letter r) (i : I) : Finset (Fin (d.bf i)) :=
  decode (d.cut i) (fun u => x (block_pos d i u))

def markView (d : Plan Ω I G R A r) (x : Ω → Letter r) (z : Tag r A) : Finset (Fin (d.mf z)) :=
  decode z.1 (fun u => x (marker_pos d z u))

namespace Compatible
variable {d : Plan Ω I G R A r} {y : Ω → Letter r} (e : Compatible d y) (x : Ω → Letter r)
include e

theorem mainView_at (i : I) :
    HEq (mainView d x i) (mainView (retarget d y) x i) :=
  raw_decode (congrFun e.main i) rfl rfl (d.cut i) x

theorem markView_at (z : Tag r A) :
    HEq (markView d x z) (markView (retarget d y) x z) :=
  raw_decode (congrFun e.marker z) rfl rfl z.1 x

theorem mainView_eq :
    HEq (mainView d x) (mainView (retarget d y) x) :=
  family_heq (B := fun f => Finset (Fin f)) e.bf_all (e.mainView_at x)

theorem markView_eq :
    HEq (markView d x) (markView (retarget d y) x) :=
  family_heq (B := fun f => Finset (Fin f)) e.mf_all (e.markView_at x)

theorem mainView_map (i : I) :
    (mainView d x i).map (finCongr (e.bf i)).toEmbedding = mainView (retarget d y) x i :=
  cast_image (e.bf i) (e.mainView_at x i)

theorem markView_map (z : Tag r A) :
    (markView d x z).map (finCongr (e.mf z)).toEmbedding = markView (retarget d y) x z :=
  cast_image (e.mf z) (e.markView_at x z)

end Compatible

#print axioms Compatible.reverse
#print axioms Compatible.mainView_at
#print axioms Compatible.markView_at
#print axioms Compatible.mainView_eq
#print axioms Compatible.markView_eq
#print axioms Compatible.mainView_map
#print axioms Compatible.markView_map
end Dasef.Joint
