import JointMembersOwner

/-! Simultaneous transfer of the physical hit data to any other
member of the same central tile. There is no regularity assumption on y. -/

noncomputable section
namespace Dasef.Joint
open Finset Corner Layout Realization Words
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Gross.Prepared r K n T ε} {t : Fin r → Fin K}
  (f : Central.Family p t) (b : Central.Piece f)
  (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)

theorem members (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hblock : ∀ j, (d.block (j,t j),d.cut (j,t j)) = f.c.d.block b.1 j)
    (s : Index r K → Decode.Seed n)
    (hs : ∀ j, s (j,t j) = Decode.seed p.s.reg (f.c.d.base b.1) j)
    (x : Word n r) (hx : Central.contains f b x) (hcomp : Compatible d x)
    (l : Fin r → ℕ) (hr : ∀ j, Fibre.initial (Layers.tally x) j = Central.origin p t j + l j)
    (hc : ∀ i, (mainView d x i).card = (selected d i).card + prior t (Decode.width T K n) l i)
    (y : Word n r) (hy : Central.contains f b y) :
    Compatible d y ∧ markView d y = markView d x ∧
    (∀ i : Index r K, i.2 ≠ t i.1 → mainView d y i = mainView d x i) ∧
    (∃ m : Fin r → ℕ, (∀ j, m j ≤ Decode.width T K n) ∧
      (∀ j, Fibre.initial (Layers.tally y) j = Central.origin p t j + m j) ∧
      ∀ i, (mainView d y i).card = (selected d i).card + prior t (Decode.width T K n) m i) ∧
    ∀ j, (startBlocks d (Decode.width T K n) p.s.table s (j,t j)).owner (mainView d y (j,t j)) =
      (startBlocks d (Decode.width T K n) p.s.table s (j,t j)).owner (mainView d x (j,t j)) := by
  have H := tile_sites f b d hd hcut hblock x hx hcomp
  have hk := H.lower x hx l hr hc
  exact ⟨H.compatible x y hx hy hcomp,H.markers x y hx hy,H.others x y hx hy,
    H.offsets x hx l hc hk y hy,H.owners hk s hs x y hx hy⟩

#print axioms members
end Dasef.Joint
