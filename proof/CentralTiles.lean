import CentralRanks
import CanonTile
import HullGrid

/-! Each cell carries a product of physical chain labels over every
skeleton. Membership records the subsets, their ranks and those labels. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

abbrev Labels (a : f.c.X) := ∀ i, Fin (f.c.B a i).count
abbrev Piece := Σ a : f.c.X, Labels f a

def label (a : f.c.X) (z : Choice f a) : Labels f a :=
  Canon.frameLabel f.c.d a z (Decode.seed p.s.reg (f.c.d.base a)) p.s.table

def contains (b : Piece f) (x : Word n r) : Prop :=
  ∃ z : Choice f b.1,
    f.c.d.fill b.1 z = x ∧ InBand f b.1 z ∧ label f b.1 z = b.2

theorem realized (b : Piece f) : ∃ x, contains f b x := by
  obtain ⟨z,hz,he⟩ := Canon.frame_surjective f.c.d b.1
    (Decode.seed p.s.reg (f.c.d.base b.1)) p.s.table b.2
  refine ⟨f.c.d.fill b.1 z,z,rfl,?_,he⟩
  intro i
  rw [hz]
  exact (f.c.B b.1 i).pivot_band

theorem enters (b : Piece f) (x : Word n r) (h : contains f b x) :
    inside p t x := by
  obtain ⟨z,rfl,hz,_⟩ := h
  exact (band_iff f _ z).mp hz

theorem disjoint (x : Word n r) {b c : Piece f}
    (hb : contains f b x) (hc : contains f c x) : b = c := by
  obtain ⟨a,u⟩ := b
  obtain ⟨a',v⟩ := c
  obtain ⟨z,hz,_,hu⟩ := hb
  obtain ⟨z',hz',_,hv⟩ := hc
  change label f a z = u at hu
  change label f a' z' = v at hv
  have hh : (⟨a,z⟩ : Σ a, Choice f a) = ⟨a',z'⟩ :=
    Hull.fill_injective f.c.d f.c.L (hz.trans hz'.symm)
  exact (congrArg (Sigma.mk a) hu.symm).trans
    ((congrArg (fun y : Σ a, Choice f a => (⟨y.1,label f y.1 y.2⟩ : Piece f)) hh).trans
      (congrArg (Sigma.mk a') hv))

theorem cover (x : Word n r) (h : eligible p t x) :
    ∃! b, contains f b x := by
  obtain ⟨a,z,hz⟩ := f.covers x h
  have hx : InBand f a z := (band_iff f a z).mpr (hz.symm ▸ h.2)
  have hb : contains f ⟨a,label f a z⟩ x := ⟨z,hz,hx,rfl⟩
  exact ⟨_,hb,fun _ hy => disjoint f x hy hb⟩

variable (F : ∀ t, Family p t)
abbrev Tile := Σ t, Piece (F t)

def member (b : Tile F) (x : Word n r) := contains (F b.1) b.2 x

theorem apart (hl : 0 < length T K n) (x : Word n r)
    {b c : Tile F} (hb : member F b x) (hc : member F c x) : b = c := by
  obtain ⟨i,b⟩ := b
  obtain ⟨j,c⟩ := c
  have h : i = j := unique p i (enters (F i) b x hb) (enters (F j) c x hc) hl
  subst j
  exact congrArg (Sigma.mk i) (disjoint (F i) x hb hc)

theorem covers (hl : 0 < length T K n) (x : Word n r)
    (hg : GridWord p x) (hx : x ∉ exceptions p.s) : ∃! b, member F b x := by
  obtain ⟨i,hi⟩ := (grid_iff p x hl).mp hg
  obtain ⟨b,hb,_⟩ := cover (F i) x ⟨hx,hi⟩
  exact ⟨⟨i,b⟩,hb,fun _ hy => apart F hl x hy hb⟩

#print axioms realized
#print axioms enters
#print axioms disjoint
#print axioms cover
#print axioms apart
#print axioms covers
end Dasef.Central
