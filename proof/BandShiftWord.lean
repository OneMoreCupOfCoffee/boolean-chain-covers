import BandShiftComplete
import WordMarks

/-!
# Restoring a physical word from an arbitrary point of a tile

The input word need only realize its observed offsets. Completing the
skeleton at the starts does not assume that a current chain contains that
rank. All marker subsets and all noncurrent free subsets stay fixed.
-/

namespace Dasef.BandShift

open Designation Words

variable {r K : ℕ} {A Ω F : Type} [AddCommGroup A] [Fintype A] [Fintype F]
    {m : Fin r × A → Marker} {p : Fin r × Fin K → Block}
    (a : Atlas Ω F r A m p)

private theorem model_marker (x : Data r A) (htag : ∀ z, a.tag z = z) :
    (a.model x).marker = marker := by
  funext z
  change markerWeight (a.tag z) = marker z
  rw [htag]
  rfl

private theorem model_block (x : Data r A) (hcut : ∀ i, a.cut i = i.1) :
    (a.model x).block = block := by
  funext i
  change blockWeight (a.cut i) = block i
  rw [hcut]
  rfl

variable [Fintype Ω]

private theorem observed (x : Data r A) (u : Ω → Letter r) (hu : a.matchesWord u) :
    a.observe u =
      (a.model x).total (fun z => ((a.read u).1 z).card) (fun i => ((a.read u).2 i).card) := by
  have h := a.observe_pack x (a.read u)
  rw [a.pack_read hu] at h
  exact h

variable (H : Fin r → Fin K → A) (t : Fin r → Fin K) (w : ℕ) (base : Fin r → ℕ)

/-- A word with offsets d yields a concrete completion whose observed ranks
and hashes are exactly the starts. The completion may be outside the tile. -/
theorem complete_target (hcut : ∀ i, a.cut i = i.1)
    (u : Ω → Letter r) (d : Fin r → ℕ) (hmatch : a.matchesWord u)
    (hc : ∀ i, ((a.read u).2 i).card = (p i).k + (p i).earlierSteps + offset t d i)
    (ht : a.observe u = target base H t w + (d, 0)) :
    a.observe (complete a u) = target base H t w := by
  let g := a.model (target base H t w)
  have hb : g.block = block := model_block a _ hcut
  have he := observed a (target base H t w) u hmatch
  rw [funext hc, total_offset g hb t d] at he
  obtain ⟨hv, hz, _, _, hi⟩ := complete_spec a u t d hc
  rw [observed a (target base H t w) (complete a u) hv, hz, funext hi]
  exact add_right_cancel (he.symm.trans ht)

variable [DecidableEq A] [NeZero K]

/-- Read a completed word at the band starts. The reference data and
the computed displacement supply exactly the needed constraint identity. -/
theorem completed_shift (htag : ∀ z, a.tag z = z) (hcut : ∀ i, a.cut i = i.1)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hw : ∀ j b, (p (j,b)).w = w)
    (hp : ∀ j b, Requested (p (j,b)) b (t j))
    (v : Ω → Letter r) (hmatch : a.matchesWord v)
    (hz : ∀ z, (a.read v).1 z = (m z).A)
    (hc : ∀ i, ((a.read v).2 i).card = (p i).k + (p i).earlierSteps)
    (ht : a.observe v = target base H t w) :
    (a.model (start base H)).total (fun z => (m z).a)
      (fun i => (p i).k + (p i).earlierSteps) =
    start base H + Constraints.shift m p (a.model (start base H)) := by
  have he := observed a (start base H) v hmatch
  rw [funext hz, funext hc] at he
  exact he.symm.trans (ht.trans (target_eq m p _ H t w base
    (model_marker a _ htag) (model_block a _ hcut) rfl hu hw hp))

/-- The same identity follows from any matching word at arbitrary offsets.
A single point in the designated chain product suffices. -/
theorem word_shift (htag : ∀ z, a.tag z = z) (hcut : ∀ i, a.cut i = i.1)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hw : ∀ j b, (p (j,b)).w = w)
    (hp : ∀ j b, Requested (p (j,b)) b (t j))
    (u : Ω → Letter r) (d : Fin r → ℕ) (hmatch : a.matchesWord u)
    (hz : ∀ z, (a.read u).1 z = (m z).A)
    (hc : ∀ i, ((a.read u).2 i).card = (p i).k + (p i).earlierSteps + offset t d i)
    (ht : a.observe u = target base H t w + (d, 0)) :
    (a.model (start base H)).total (fun z => (m z).a)
      (fun i => (p i).k + (p i).earlierSteps) =
    start base H + Constraints.shift m p (a.model (start base H)) := by
  obtain ⟨hv, hr, _, _, hi⟩ := complete_spec a u t d hc
  exact completed_shift a H t w base htag hcut hu hw hp (complete a u) hv
    (fun z => by rw [hr, hz]) hi (complete_target a H t w base hcut u d hmatch hc ht)

/-- The restored marker and block counts are admissible for the initial
rank and hash layer associated with this physical atlas. -/
theorem restore_word (htag : ∀ z, a.tag z = z) (hcut : ∀ i, a.cut i = i.1)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hw : ∀ j b, (p (j,b)).w = w)
    (hp : ∀ j b, Requested (p (j,b)) b (t j))
    (u : Ω → Letter r) (d : Fin r → ℕ) (hmatch : a.matchesWord u)
    (hz : ∀ z, (a.read u).1 z = (m z).A)
    (hc : ∀ i, ((a.read u).2 i).card = (p i).k + (p i).earlierSteps + offset t d i)
    (ht : a.observe u = target base H t w + (d, 0))
    (other : ℕ) (ha : ∀ z, (m z).u ≤ (m z).a) :
    ((a.model (start base H)).layer other).allowed
      (fun z => (m z).a - (m z).u) (fun i => (p i).k) :=
  Constraints.restore m p _ other ha
    (word_shift a H t w base htag hcut hu hw hp u d hmatch hz hc ht)

#print axioms complete_target
#print axioms completed_shift
#print axioms word_shift
#print axioms restore_word

end Dasef.BandShift

