import JointSitesView
import Realization

/-! Read the physical initial word in the target atlas. Matching implies
that the full dependent arrays, including their enumeration, are the same
as the two smaller-letter selections made directly on the initial word. -/
noncomputable section
namespace Dasef.Joint
open Layout Words Realization Chains
variable {r K : ℕ} {Ω G R A : Type} [Fintype Ω] [AddCommGroup A] [DecidableEq A]
    {d : Plan Ω (Index r K) G R A r}
    {t : Fin r → Fin K} {w : ℕ} {l : Fin r → ℕ} {h : valid d t w l}
    {D : ∀ i, SCD (band d t w l h i).cube} {H : Fin r → Fin K → A}
    {y : Ω → Letter r}
    (hm : (atlas d t w l h D H).matchesWord y)

theorem read_view (x : Ω → Letter r) :
    (atlas d t w l h D H).read x = (markView d x,mainView d x) := rfl

include hm

theorem compatible : Compatible d y :=
  atlas_compatible (d := d) (m := marks d t H) (p := blocks d t w l h D)
    (hm := fun _ => rfl) (hb := Realization.block_size d t w l h D) hm

theorem read_main (i : Index r K) :
    HEq (((atlas d t w l h D H).read y).2 i) (selected (retarget d y) i) :=
  (compatible hm).mainView_at y i

theorem read_marker (z : Tag r A) :
    HEq (((atlas d t w l h D H).read y).1 z) (mlow (retarget d y) z) :=
  (compatible hm).markView_at y z

theorem read_mains :
    HEq ((atlas d t w l h D H).read y).2 (selected (retarget d y)) :=
  (compatible hm).mainView_eq y

theorem read_markers :
    HEq ((atlas d t w l h D H).read y).1 (mlow (retarget d y)) :=
  (compatible hm).markView_eq y

theorem read_main_card (i : Index r K) :
    (((atlas d t w l h D H).read y).2 i).card = (selected (retarget d y) i).card :=
  card_eq ((compatible hm).bf i) (read_main hm i)

theorem read_marker_card (z : Tag r A) :
    (((atlas d t w l h D H).read y).1 z).card = (mlow (retarget d y) z).card :=
  card_eq ((compatible hm).mf z) (read_marker hm z)

theorem read_main_map (i : Index r K) :
    (((atlas d t w l h D H).read y).2 i).map (finCongr ((compatible hm).bf i)).toEmbedding =
      selected (retarget d y) i :=
  (compatible hm).mainView_map y i

theorem read_marker_map (z : Tag r A) :
    (((atlas d t w l h D H).read y).1 z).map (finCongr ((compatible hm).mf z)).toEmbedding =
      mlow (retarget d y) z :=
  (compatible hm).markView_map y z

#print axioms read_view
#print axioms compatible
#print axioms read_main
#print axioms read_marker
#print axioms read_mains
#print axioms read_markers
#print axioms read_main_card
#print axioms read_marker_card
#print axioms read_main_map
#print axioms read_marker_map
end Dasef.Joint
