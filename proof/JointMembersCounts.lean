import JointMembersViews
import JointKernel

/-! Physical counts of a current block determine its starting
band. Only the current offsets can change with a new member. -/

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
include H

theorem lower (x : Word n r) (hx : Central.contains f b x) (l : Fin r → ℕ)
    (hr : ∀ j, Fibre.initial (Layers.tally x) j = Central.origin p t j + l j)
    (hc : ∀ i, (mainView d x i).card = (selected d i).card + prior t (Decode.width T K n) l i)
    (j : Fin r) :
    (selected d (j,t j)).card = (f.c.B b.1 j).k := by
  obtain ⟨u,hu,_⟩ := hx
  have h := hc (j,t j)
  rw [H.view_size u x hu j,Central.owner_offsets f b x u hu l hr j] at h
  simpa [prior,BandShift.offset] using h.symm

theorem band_eq (hk : ∀ j, (selected d (j,t j)).card = (f.c.B b.1 j).k) (j : Fin r) :
    makeBand (d.bf (j,t j)) (selected d (j,t j)).card (Decode.width T K n) =
      f.c.B b.1 j := by
  rw [hk,H.free_count]
  have hw : Decode.width T K n = (f.c.B b.1 j).w := (f.c.width b.1 j).symm
  rw [hw]
  have exact_band (B : Chains.Band) : makeBand B.f B.k B.w = B := by
    obtain ⟨f,k,w,h⟩ := B
    have aux (a b : ℕ) (hab : a + b ≤ f) (ha : a = k) (hb : b = w) :
        (⟨f,a,b,hab⟩ : Chains.Band) = ⟨f,k,w,h⟩ := by
      subst a b
      rfl
    exact aux (min k f) (min w (f - min k f)) (by omega) (by omega) (by omega)
  exact exact_band _

theorem offsets (x : Word n r) (hx : Central.contains f b x) (l : Fin r → ℕ)
    (hc : ∀ i, (mainView d x i).card = (selected d i).card + prior t (Decode.width T K n) l i)
    (hk : ∀ j, (selected d (j,t j)).card = (f.c.B b.1 j).k)
    (y : Word n r) (hy : Central.contains f b y) :
    ∃ m : Fin r → ℕ, (∀ j, m j ≤ Decode.width T K n) ∧
      (∀ j, Fibre.initial (Layers.tally y) j = Central.origin p t j + m j) ∧
      ∀ i, (mainView d y i).card = (selected d i).card + prior t (Decode.width T K n) m i := by
  obtain ⟨m,hm,hr⟩ := Central.enters f b y hy
  refine ⟨m,hm,hr,?_⟩
  rintro ⟨j,k⟩
  by_cases he : k = t j
  · subst k
    obtain ⟨v,hv,_⟩ := hy
    rw [H.view_size v y hv j,Central.owner_offsets f b y v hv m hr j,hk]
    simp [prior,BandShift.offset]
  · rw [H.others x y hx hy (j,k) he,hc]
    simp [prior,BandShift.offset,he]

end TileSites
#print axioms TileSites.lower
#print axioms TileSites.band_eq
#print axioms TileSites.offsets
end Dasef.Joint
