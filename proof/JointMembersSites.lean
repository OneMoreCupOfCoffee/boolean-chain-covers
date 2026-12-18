import JointSitesView
import CentralOwnerInput

/-! Align a tile's entire free coordinates with the main sites of
the starting plan via any compatible member. -/

noncomputable section
namespace Dasef.Joint
open Finset Corner Layout Realization Words
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Gross.Prepared r K n T ε} {t : Fin r → Fin K}
  (f : Central.Family p t) (b : Central.Piece f)
  (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)

structure TileSites : Prop where
  cut : ∀ i, d.cut i = i.1
  block : ∀ j, (d.block (j,t j),d.cut (j,t j)) = f.c.d.block b.1 j
  positions : ∀ j, Set.range (Canon.free f.c.d b.1 j) = {k | d.main (j,t j) k}

theorem tile_sites (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hblock : ∀ j, (d.block (j,t j),d.cut (j,t j)) = f.c.d.block b.1 j)
    (x : Word n r) (hx : Central.contains f b x) (hcomp : Compatible d x) :
    TileSites f b d := by
  obtain ⟨u,hu,_⟩ := hx
  have ha : Canon.Aligned f.c.d b.1 u (retarget d x) t :=
    ⟨hd,hu.symm,hblock,fun j => hcut (j,t j)⟩
  refine ⟨hcut,hblock,fun j => ?_⟩
  rw [hcomp.main]
  exact Canon.same_sites ha j

namespace TileSites
variable {f b d} (H : TileSites f b d)
include H

theorem same (j : Fin r) :
    Set.range (Orient.sites d (j,t j)) = Set.range (Canon.free f.c.d b.1 j) :=
  (Canon.sites_range _ _).trans (H.positions j).symm

theorem free_count (j : Fin r) :
    d.bf (j,t j) = (f.c.B b.1 j).f :=
  (Canon.sizes (H.same j) d.target j).1

theorem view_size (u : Central.Choice f b.1) (x : Word n r) (hu : f.c.d.fill b.1 u = x)
    (j : Fin r) : (mainView d x (j,t j)).card = (u j).card := by
  change (Canon.chosen (Orient.sites d (j,t j)) x (d.cut (j,t j))).card = _
  rw [H.cut]
  refine (Canon.sizes (H.same j) x j).2.trans ?_
  rw [← hu,Canon.free_choice]

theorem moves (x y : Word n r) (hx : Central.contains f b x) (hy : Central.contains f b y)
    (k : Fin n) (h : y k ≠ x k) :
    ∃ j, d.main (j,t j) k ∧ (y k = left j ∨ y k = right j) := by
  obtain ⟨u,rfl,_⟩ := hx
  obtain ⟨v,rfl,_⟩ := hy
  obtain ⟨⟨j,i⟩|w,rfl⟩ := (f.c.d.atSite b.1).symm.surjective k
  · have hm : Canon.free f.c.d b.1 j i ∈ Set.range (Canon.free f.c.d b.1 j) :=
      Set.mem_range_self _
    have hp := hm
    rw [H.positions] at hm
    rw [Canon.free_range _ _ v] at hp
    exact ⟨j,hm,hp.2⟩
  · rw [f.c.d.on_fixed,f.c.d.on_fixed] at h
    exact (h rfl).elim

end TileSites
#print axioms tile_sites
#print axioms TileSites.same
#print axioms TileSites.free_count
#print axioms TileSites.view_size
#print axioms TileSites.moves
end Dasef.Joint
