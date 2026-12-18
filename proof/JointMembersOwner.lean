import JointMembersCounts

/-! Reindex a starting block's owner through the canonical physical
ordering. Every filling with the specified tile label has the same owner. -/

noncomputable section
namespace Dasef.Joint
open Finset Corner Layout Realization Words
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Gross.Prepared r K n T ε} {t : Fin r → Fin K}
  (f : Central.Family p t) (b : Central.Piece f)
  (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)

namespace TileSites
variable {f b d} (H : TileSites f b d)
  (hk : ∀ j, (selected d (j,t j)).card = (f.c.B b.1 j).k)
  (s : Index r K → Decode.Seed n)
  (hs : ∀ j, s (j,t j) = Decode.seed p.s.reg (f.c.d.base b.1) j)

include hs in
theorem member_label (j : Fin r) (x : Word n r) (hx : Central.contains f b x) :
    let i := (j,t j)
    let B := makeBand (d.bf i) (selected d i).card (Decode.width T K n)
    let σ := Orient.orders d i p.s.table (s i)
    Fin.cast (congrArg Chains.Band.count (H.band_eq hk j))
      (B.relabel σ ((startBlocks d (Decode.width T K n) p.s.table s i).owner
        (mainView d x i))) = b.2 j := by
  intro i B σ
  obtain ⟨u,hu,hband,hlabel⟩ := hx
  have hv : B.k ≤ (mainView d x i).card ∧ (mainView d x i).card ≤ B.k + B.w := by
    have he : B = f.c.B b.1 j := H.band_eq hk j
    rw [he,H.view_size u x hu j]
    exact hband j
  have he : Set.range (Orient.sites d i) = Set.range (Canon.free f.c.d b.1 j) := H.same j
  have h := Canon.transport (H.band_eq hk j) (e := Orient.sites d i)
    (e' := Canon.free f.c.d b.1 j) he x (d.cut i) (p.s.table (s i) (d.block i,d.cut i)) hv
  refine h.trans ?_
  change Canon.owner (f.c.B b.1 j) (Canon.free f.c.d b.1 j) x (d.cut (j,t j))
    (p.s.table (s (j,t j)) (d.block (j,t j),d.cut (j,t j))) = b.2 j
  rw [H.block, H.cut,hs,← hu]
  unfold Canon.owner
  rw [Canon.free_choice]
  exact congrFun hlabel j

include H hk hs in
theorem owners (x y : Word n r) (hx : Central.contains f b x) (hy : Central.contains f b y)
    (j : Fin r) :
    (startBlocks d (Decode.width T K n) p.s.table s (j,t j)).owner (mainView d y (j,t j)) =
      (startBlocks d (Decode.width T K n) p.s.table s (j,t j)).owner (mainView d x (j,t j)) := by
  let i := (j,t j)
  let B := makeBand (d.bf i) (selected d i).card (Decode.width T K n)
  let σ := Orient.orders d i p.s.table (s i)
  have he := (H.member_label hk s hs j y hy).trans (H.member_label hk s hs j x hx).symm
  exact (B.relabel σ).injective
    ((finCongr (congrArg Chains.Band.count (H.band_eq hk j))).injective he)

end TileSites
#print axioms TileSites.member_label
#print axioms TileSites.owners
end Dasef.Joint
