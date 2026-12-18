import Decode
import DecodeHistory

/-! Read the schedule at any synchronized tuple from the cyclic
hashes of a physical word. Matching this view is an explicit premise. -/
noncomputable section
namespace Dasef.Decode
open Corner Layout Realization
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)]
  (reg : LayoutMap n r K (Alphabet r K n)) (x : Word n r) (t : Fin r → Fin K)
  (a : State reg x t) (s : Index r K → Seed n)

def bands (u : Set.range (group reg x) → Fin K) : Fin r → Fin K :=
  History.t (classes (group reg x))
    (Mix.synced (classes (group reg x)) (onto (group reg x)) t a.1) u

theorem bands_now :
    bands reg x t a (Mix.now (classes (group reg x)) (onto (group reg x)) t) = t := by
  funext j
  unfold bands History.t
  exact (Equiv.symm_apply_eq _).mpr
    (Mix.aligned (classes (group reg x)) (onto (group reg x)) t a.1 j).symm

theorem distinct (j : Fin r) : Function.Injective (history reg x t a s j) := by
  intro k b he
  by_contra h
  exact (History.separate (classes (group reg x))
    (Mix.synced (classes (group reg x)) (onto (group reg x)) t a.1)
    (Mix.now (classes (group reg x)) (onto (group reg x)) t)
    (ids (group reg x)) a.2.1 (Packing.keep t (perm reg x) a.2.2)
    (History.lock t (seed reg x) s) (codec r K n) j h).2 he

variable (u : Set.range (group reg x) → Fin K) (y : Word n r)
  (hy : hash reg y = History.view (history reg x t a s) (bands reg x t a u))

include hy in
theorem partition (i j : Fin r) :
    group reg y i = group reg y j ↔ group reg x i = group reg x j := by
  have h := History.collisions (classes (group reg x))
    (Mix.synced (classes (group reg x)) (onto (group reg x)) t a.1)
    (Mix.now (classes (group reg x)) (onto (group reg x)) t)
    (ids (group reg x)) a.2.1 (Packing.keep t (perm reg x) a.2.2)
    (History.lock t (seed reg x) s) (codec r K n) u i j
  change History.key (codec r K n) (hash reg y) i =
    History.key (codec r K n) (hash reg y) j ↔ _
  rw [hy]
  exact h.trans ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

include hy in
theorem recover (j : Fin r) :
    ((rule reg y j).1, seed reg y j) =
      ((plan reg x t a).block (j,bands reg x t a u j),
        History.lock t (seed reg x) s (j,bands reg x t a u j)) := by
  rw [← readout,hy]
  exact History.recover (classes (group reg x))
    (Mix.synced (classes (group reg x)) (onto (group reg x)) t a.1)
    (Mix.now (classes (group reg x)) (onto (group reg x)) t)
    (ids (group reg x)) a.2.1 (Packing.keep t (perm reg x) a.2.2)
    (History.lock t (seed reg x) s) (codec r K n) (onto (group reg x)) reg x u j

#print axioms bands_now
#print axioms distinct
#print axioms partition
#print axioms recover
end Dasef.Decode
