import JointMembers
import JointEvent

/-! Each fixed run hitting one member of a tile also hits every other
member at its own bounded offsets. No resampling or averaging is needed. -/

noncomputable section
namespace Dasef.Joint
open Finset Corner Layout Realization Words
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Gross.Prepared r K n T ε} {t : Fin r → Fin K}
  (f : Central.Family p t) (b : Central.Piece f)
  (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)

open Designation Dasef.Path

theorem asks_transfer {P : Ix r K → Block} {X Y : BlockState P} {u : Picks P}
    (hx : asks P t X u) (hother : ∀ i : Ix r K, i.2 ≠ t i.1 → Y i = X i)
    (howner : ∀ j, (P (j,t j)).owner (Y (j,t j)) = (P (j,t j)).owner (X (j,t j))) :
    asks P t Y u := by
  rintro ⟨j,k⟩
  by_cases he : k = t j
  · subst k
    simpa only [accepts,lt_self_iff_false,ite_false,howner j] using hx (j,t j)
  · rw [hother (j,k) he]
    exact hx (j,k)

theorem propagate (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hblock : ∀ j, (d.block (j,t j),d.cut (j,t j)) = f.c.d.block b.1 j)
    (s : Index r K → Decode.Seed n)
    (hs : ∀ j, s (j,t j) = Decode.seed p.s.reg (f.c.d.base b.1) j)
    (x : Word n r) (hx : Central.contains f b x)
    (l : Fin r → ℕ) (hr : ∀ j, Fibre.initial (Layers.tally x) j = Central.origin p t j + l j)
    (H : Fin r → Fin K → Decode.Alphabet r K n)
    (q : Run d (Decode.width T K n) p.s.table s)
    (hit : Hit d t (Decode.width T K n) l p.s.table s H x q)
    (y : Word n r) (hy : Central.contains f b y) :
    ∃ m : Fin r → ℕ, (∀ j, m j ≤ Decode.width T K n) ∧
      Hit d t (Decode.width T K n) m p.s.table s H y q := by
  obtain ⟨hyc,hmark,hother,⟨m,hm,_,hc⟩,howner⟩ :=
    members f b d hd hcut hblock s hs x hx hit.fits l hr hit.size y hy
  refine ⟨m,hm,hyc,hit.ready,hc,?_,asks_transfer hit.blocks hother howner⟩
  intro z
  rw [hmark]
  exact hit.markers z

#print axioms asks_transfer
#print axioms propagate
end Dasef.Joint
