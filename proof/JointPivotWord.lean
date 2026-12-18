import JointNestCover
import CentralTiles

/-! Every physical tile contains a word at its vector of pivot ranks.
In one cell the vector depends only on the bands. A permutation
covering two such tiles of equal bands forces the tiles to coincide. -/
noncomputable section
namespace Dasef.Joint
open Corner Gross Central

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Prepared r K n T ε} {t : Fin r → Fin K}

theorem piece_pivot (f : Family p t) (b : Piece f) :
    ∃ x, contains f b x ∧ ∀ j, Fibre.initial (Layers.tally x) j =
      origin p t j + ((f.c.B b.1 j).pivot - (f.c.B b.1 j).k) := by
  obtain ⟨z,hz,he⟩ := Canon.frame_surjective f.c.d b.1
    (Decode.seed p.s.reg (f.c.d.base b.1)) p.s.table b.2
  refine ⟨f.c.d.fill b.1 z,⟨z,rfl,?_,he⟩,?_⟩
  · intro j
    rw [hz]
    exact (f.c.B b.1 j).pivot_band
  · intro j
    rw [Hull.fill_ranks,Pi.add_apply,hz,← entry f j,← f.c.base b.1 j,add_assoc,
      Nat.add_sub_of_le (f.c.B b.1 j).pivot_band.1]

variable (F : ∀ t, Family p t)

def bands (a : Tile F) := (F a.1).c.B a.2.1

theorem tile_pivot (a : Tile F) :
    ∃ x, member F a x ∧ ∀ j, Fibre.initial (Layers.tally x) j =
      origin p a.1 j + ((bands F a j).pivot - (bands F a j).k) :=
  piece_pivot (F a.1) a.2

theorem pivot_unique (hl : 0 < length T K n) (π : Equiv.Perm (Fin n)) (a b : Tile F)
    (hπa : ∀ x, member F a x → Prefix.covers π x)
    (hπb : ∀ x, member F b x → Prefix.covers π x)
    (ha : a.1 = b.1) (he : bands F a = bands F b) : a = b := by
  obtain ⟨x,hx,hxx⟩ := tile_pivot F a
  obtain ⟨y,hy,hyy⟩ := tile_pivot F b
  have e : x = y := by
    apply covered_unique (hπa x hx) (hπb y hy)
    intro j
    rw [hxx,hyy,ha,he]
  exact apart F hl y (e ▸ hx) hy

#print axioms piece_pivot
#print axioms tile_pivot
#print axioms pivot_unique
end Dasef.Joint
