import JointPivot
import JointNestPath
import JointPropagate

/-! Fixed compatible plan and synchronized schedule. One hit per
tile suffices for one permutation covering the whole family. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner
open scoped Classical
variable {n r K : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Gross.Prepared r K n T ε} (F : ∀ t, Central.Family p t)
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)
    (s : Index r K → Decode.Seed n) (H : Fin r → Fin K → Decode.Alphabet r K n)
    (q : Run d (Decode.width T K n) p.s.table s)

def tileHit (a : Central.Tile F) : Prop :=
  (∀ j, (d.block (j,a.1 j),d.cut (j,a.1 j)) = (F a.1).c.d.block a.2.1 j) ∧
  (∀ j, s (j,a.1 j) = Decode.seed p.s.reg ((F a.1).c.d.base a.2.1) j) ∧
  ∃ x, Central.member F a x ∧ ∃ l : Fin r → ℕ,
    (∀ j, Fibre.initial (Layers.tally x) j = Central.origin p a.1 j + l j) ∧
    Hit d a.1 (Decode.width T K n) l p.s.table s H x q

theorem tile_band_hit (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (a : Central.Tile F) (ha : tileHit F d s H q a) :
    bands F a = startBands d (Decode.width T K n) a.1 := by
  obtain ⟨hb,_,x,hx,l,hr,h⟩ := ha
  exact tile_bands F a d hd hcut hb x hx h.fits l hr h.size

theorem tile_order (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hq : 0 < density d (Decode.width T K n) p.s.table s q) :
    ∃ π, ∀ a : Central.Tile F, tileHit F d s H q a →
      ∀ x, Central.member F a x → Prefix.covers π x := by
  obtain ⟨π,hπ⟩ := one_order d hcut (Decode.width T K n) p.s.table s H q hq
  refine ⟨π,?_⟩
  rintro a ⟨hb,hs,x,hx,l,hr,h⟩ y hy
  obtain ⟨m,hm,h'⟩ := propagate (F a.1) a.2 d hd hcut hb s hs x hx l hr H q h y hy
  exact hπ y a.1 m hm h'

theorem tile_count (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hq : 0 < density d (Decode.width T K n) p.s.table s q) (hl : 0 < length T K n)
    (c : Setoid (Fin r)) (z : Shared.Universe K n c) (E : Finset (Central.Tile F))
    (hsync : ∀ a ∈ E, Mix.agree (Shared.index c) (Shared.surj c) a.1 z.2.1)
    (hhit : ∀ a ∈ E, tileHit F d s H q a) :
    E.card ≤ K ^ Partition.degree c := by
  obtain ⟨π,hπ⟩ := tile_order F d s H q hd hcut hq
  exact start_pivot_count F hl π c z E d (Decode.width T K n)
    (fun a ha => hπ a (hhit a ha)) hsync (fun a ha => tile_band_hit F d s H q hd hcut a (hhit a ha))

#print axioms tile_band_hit
#print axioms tile_order
#print axioms tile_count
end Dasef.Joint
