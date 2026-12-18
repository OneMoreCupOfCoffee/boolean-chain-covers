import CentralTiles
import DecodePrepared
import CanonMatch

/-! At every conditional schedule the decoded current plan has the same
physical queries, seed vector and band as the observed frame filling. -/
noncomputable section
namespace Dasef.Central
open Corner Gross Realization
open scoped Classical

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)
  (b : Piece f) (x : Word n r)

theorem owner_aligned (z : Choice f b.1) (hz : f.c.d.fill b.1 z = x)
    (a : Decode.State p.s.reg x t) :
    Canon.Aligned f.c.d b.1 z (Decode.plan p.s.reg x t a) t := by
  have hd : Decode.rule p.s.reg x = f.c.d.block b.1 := by
    rw [← hz]
    exact decoded f b.1 z
  refine ⟨rfl,hz.symm,?_,fun _ => rfl⟩
  intro j
  rw [← hd]
  exact Prod.ext (Decode.present p.s.reg x t a j) rfl

theorem owner_seed (z : Choice f b.1) (hz : f.c.d.fill b.1 z = x) :
    Decode.seed p.s.reg x = Decode.seed p.s.reg (f.c.d.base b.1) := by
  rw [← hz]
  exact Decode.seed_stable _ _ _ fun k hk =>
    f.c.d.outside b.1 z k (fun j => hk _)

theorem owner_offsets (z : Choice f b.1) (hz : f.c.d.fill b.1 z = x)
    (l : Fin r → ℕ) (hr : ∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j)
    (j : Fin r) : (z j).card = (f.c.B b.1 j).k + l j := by
  have h := hr j
  rw [← hz,Hull.fill_ranks,Pi.add_apply,← entry f j,← f.c.base b.1 j] at h
  omega

theorem owner_fit (z : Choice f b.1) (hz : f.c.d.fill b.1 z = x)
    (l : Fin r → ℕ) (hr : ∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j)
    (a : Decode.State p.s.reg x t) :
    ReserveBand.Fits (Decode.plan p.s.reg x t a) t (Decode.width T K n) l (f.c.B b.1) :=
  Canon.fits (owner_aligned f b x z hz a) (f.c.width b.1) (owner_offsets f b x z hz l hr)

#print axioms owner_aligned
#print axioms owner_seed
#print axioms owner_offsets
#print axioms owner_fit
end Dasef.Central
