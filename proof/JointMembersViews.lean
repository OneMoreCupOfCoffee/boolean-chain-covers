import JointMembersSites

/-! Moving within one piece keeps the marker sites, all active
predicates, frozen letters and all noncurrent main sites unchanged. -/

noncomputable section
namespace Dasef.Joint
open Finset Corner Layout Realization Words
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Gross.Prepared r K n T ε} {t : Fin r → Fin K}
  (f : Central.Family p t) (b : Central.Piece f)
  (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)

namespace TileSites
variable {f b d} (H : TileSites f b d) (x y : Word n r)
  (hx : Central.contains f b x) (hy : Central.contains f b y)
include H hx hy

theorem marker_fixed (u : Tag r (Decode.Alphabet r K n)) (k : Fin n)
    (hk : d.marker u k) : y k = x k := by
  by_contra h
  obtain ⟨j,hj,_⟩ := H.moves x y hx hy k h
  exact d.disjoint hk hj

theorem main_fixed (i : Index r K) (hi : i.2 ≠ t i.1) (k : Fin n) (hk : d.main i k) :
    y k = x k := by
  by_contra h
  obtain ⟨j,hj,_⟩ := H.moves x y hx hy k h
  exact hi (by rw [d.main_unique hk hj])

theorem compatible (hc : Compatible d x) : Compatible d y := by
  apply of_parts
  · intro u k hk
    have h := Eq.mp (congrFun (congrFun hc.marker u) k) hk
    refine ⟨hk.1,?_⟩
    change y k = left u.1 ∨ y k = right u.1
    rw [H.marker_fixed x y hx hy u k hk]
    exact h.2
  · intro i k hk
    refine ⟨hk.1,?_⟩
    change y k = left (d.cut i) ∨ y k = right (d.cut i)
    by_cases he : y k = x k
    · rw [he]
      exact (Eq.mp (congrFun (congrFun hc.main i) k) hk).2
    obtain ⟨j,hj,he'⟩ := H.moves x y hx hy k he
    rw [d.main_unique hk hj,H.cut]
    exact he'
  · intro k
    rw [← hc.frozen k]
    by_contra h
    obtain ⟨j,hj,_⟩ := H.moves x y hx hy k.val h
    exact k.property.2 _ hj

theorem markers : markView d y = markView d x := by
  funext u
  unfold markView
  apply congrArg (decode u.1)
  funext i
  exact H.marker_fixed x y hx hy u _
    ((d.markerSite (n := d.mf) (fun _ => rfl) u i).property)

theorem others (i : Index r K) (hi : i.2 ≠ t i.1) :
    mainView d y i = mainView d x i := by
  unfold mainView
  apply congrArg (decode (d.cut i))
  funext j
  exact H.main_fixed x y hx hy i hi _
    ((d.blockSite (k := d.bf) (fun _ => rfl) i j).property)

end TileSites
#print axioms TileSites.marker_fixed
#print axioms TileSites.main_fixed
#print axioms TileSites.compatible
#print axioms TileSites.markers
#print axioms TileSites.others
end Dasef.Joint
