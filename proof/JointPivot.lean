import JointPivotCount
import JointMembersCounts

/-! The physical starting plan fixes the whole vector of bands of
a hit tile. In particular the band hypothesis of the capacity bound
depends only on the common plan and the cell. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner

variable {n r K : ℕ} {G R A : Type}

def startBands (d : Plan (Fin n) (Index r K) G R A r) (w : ℕ) (t : Fin r → Fin K) :=
  fun j : Fin r => makeBand (d.bf (j,t j)) (selected d (j,t j)).card w

variable {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Gross.Prepared r K n T ε} (F : ∀ t, Central.Family p t)

theorem tile_bands (a : Central.Tile F)
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)
    (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hblock : ∀ j, (d.block (j,a.1 j),d.cut (j,a.1 j)) = (F a.1).c.d.block a.2.1 j)
    (x : Word n r) (hx : Central.member F a x) (hcomp : Compatible d x)
    (l : Fin r → ℕ) (hr : ∀ j, Fibre.initial (Layers.tally x) j = Central.origin p a.1 j + l j)
    (hc : ∀ i, (mainView d x i).card =
      (selected d i).card + prior a.1 (Decode.width T K n) l i) :
    bands F a = startBands d (Decode.width T K n) a.1 := by
  have H := tile_sites (F a.1) a.2 d hd hcut hblock x hx hcomp
  exact (funext (H.band_eq (H.lower x hx l hr hc))).symm

theorem start_pivot_count (hl : 0 < length T K n) (π : Equiv.Perm (Fin n))
    (c : Setoid (Fin r)) (z : Shared.Universe K n c) (E : Finset (Central.Tile F))
    (d : Plan (Fin n) (Index r K) G R A r) (w : ℕ)
    (hπ : ∀ a ∈ E, ∀ x, Central.member F a x → Prefix.covers π x)
    (hs : ∀ a ∈ E, Mix.agree (Shared.index c) (Shared.surj c) a.1 z.2.1)
    (hb : ∀ a ∈ E, bands F a = startBands d w a.1) :
    E.card ≤ K ^ Partition.degree c := by
  apply pivot_count F hl π c z E hπ hs
  intro a ha b hb' he
  exact (hb a ha).trans ((congrArg (startBands d w) he).trans (hb b hb').symm)

#print axioms tile_bands
#print axioms start_pivot_count
end Dasef.Joint
