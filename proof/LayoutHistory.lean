import LayoutSchedule

/-!
# Full marker histories and recovery of synchronized subblocks

The decoder uses only the tuple of marker values. It identifies collisions
by equal group IDs, uses the permutation of the least colliding cut, and
keeps the orientation seed of each cut.
-/

noncomputable section
namespace Dasef.Layout.History
open Schedule Words Finset
open scoped Classical

variable {Ω C K G A S : Type} {r : ℕ}

abbrev Component (r : ℕ) (G S : Type) := G × Equiv.Perm (Fin r) × S

def view (H : Fin r → K → A) (bands : Fin r → K) (j : Fin r) := H j (bands j)

def key (codec : Component r G S ≃ A) (w : Fin r → A) (j : Fin r) :=
  (codec.symm (w j)).1

def first (g : Fin r → G) (j : Fin r) : Fin r :=
  (univ.filter fun l => g l = g j).min' ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- Read the physical group and subblock together with the cut's own seed. -/
def readout (codec : Component r G S ≃ A) (w : Fin r → A) (j : Fin r) : (G × Fin r) × S :=
  ((key codec w j,
    (codec.symm (w (first (key codec w) j))).2.1 (position (key codec w) j)),
    (codec.symm (w j)).2.2)

variable (cls : Fin r → C) (sync : Fin r → Equiv.Perm K) (now : C → K)

/-- The cut-local band tuple represented by one synchronized index per class. -/
def t (j : Fin r) := (sync j).symm (now (cls j))

theorem sync_t (j : Fin r) : sync j (t cls sync now j) = now (cls j) :=
  (sync j).apply_symm_apply _

private theorem recover_first (hc : Function.Surjective cls) (g : Fin r → G)
    (h : ∀ j l, g j = g l ↔ cls j = cls l) (j : Fin r) :
    first g j = leader cls hc (cls j) := by
  apply le_antisymm
  · exact min'_le (univ.filter fun l => g l = g j) _
      (mem_filter.mpr ⟨mem_univ _,(h _ _).mpr (leader_class cls hc _)⟩)
  · have he : g (first g j) = g j :=
      (mem_filter.mp (min'_mem (univ.filter fun l => g l = g j)
        ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).2
    exact min'_le (univ.filter fun l => cls l = cls j) _ (mem_filter.mpr
      ⟨mem_univ _,(h _ _).mp he⟩)

private theorem recover_position (g : Fin r → G)
    (h : ∀ j l, g j = g l ↔ cls j = cls l) (j : Fin r) :
    position g j = position cls j := by
  apply Fin.ext
  change (before g j).card = (before cls j).card
  apply congrArg Finset.card
  ext l
  simp only [before, mem_filter, h l j]

variable [Fintype C] (pinned : C ↪ G) (free : FreeSlot now ↪ Pinned.Free pinned)

def groupAt (j : Fin r) (k : K) :=
  Pinned.extend pinned free (slot cls sync now (j,k))

/-- Group equality detects the entire synchronized slot, including its index. -/
theorem group_eq_iff (j l : Fin r) (k b : K) :
    groupAt cls sync now pinned free j k = groupAt cls sync now pinned free l b ↔
      cls j = cls l ∧ sync j k = sync l b := by
  simp only [groupAt, Function.Embedding.apply_eq_iff_eq, slot, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq]

theorem group_injective (j : Fin r) :
    Function.Injective (groupAt cls sync now pinned free j) :=
  fun _ _ h => (sync j).injective ((group_eq_iff cls sync now pinned free _ _ _ _).mp h).2

theorem group_now (j : Fin r) :
    groupAt cls sync now pinned free j (t cls sync now j) = pinned (cls j) := by
  rw [groupAt, (slot_iff cls sync now _ (cls j)).mpr ⟨rfl,sync_t cls sync now j⟩]
  rfl

variable (perm : Fin r × K → Equiv.Perm (Fin r)) (seed : Fin r × K → S)
    (codec : Component r G S ≃ A)

/-- Full marker history, in the local order of the bands of each cut. -/
def H (j : Fin r) (k : K) : A :=
  codec (groupAt cls sync now pinned free j k,perm (j,k),seed (j,k))

theorem decode_at (j : Fin r) (k : K) :
    codec.symm (H cls sync now pinned free perm seed codec j k) =
      (groupAt cls sync now pinned free j k,perm (j,k),seed (j,k)) :=
  codec.symm_apply_apply _

theorem decode_now (j : Fin r) :
    codec.symm (H cls sync now pinned free perm seed codec j (t cls sync now j)) =
      (pinned (cls j),perm (j,t cls sync now j),seed (j,t cls sync now j)) := by
  rw [decode_at, group_now]

/-- In particular every earlier band, present band and later band of
one cut have pairwise distinct group IDs and pairwise distinct hashes. -/
theorem separate (j : Fin r) {k b : K} (h : k ≠ b) :
    groupAt cls sync now pinned free j k ≠ groupAt cls sync now pinned free j b ∧
    H cls sync now pinned free perm seed codec j k ≠
      H cls sync now pinned free perm seed codec j b := by
  have hg := (group_injective cls sync now pinned free j).ne h
  exact ⟨hg,fun he => hg (congrArg Prod.fst (codec.injective he))⟩

/-- At every synchronized tuple the partition recovered from the hashes
is exactly the original cut partition. -/
theorem collisions (u : C → K) (j l : Fin r) :
    key codec (view (H cls sync now pinned free perm seed codec) (t cls sync u)) j =
    key codec (view (H cls sync now pinned free perm seed codec) (t cls sync u)) l ↔
    cls j = cls l := by
  simp only [key, view, decode_at, group_eq_iff, sync_t]
  exact ⟨And.left,fun h => ⟨h,congrArg u h⟩⟩

variable (hc : Function.Surjective cls)
    (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)

/-- Recover the physical assignment and orientation seed solely from the
simultaneous marker tuple. The common synchronized indices can be any u. -/
theorem recover (u : C → K) (j : Fin r) :
    readout codec (view (H cls sync now pinned free perm seed codec) (t cls sync u)) j =
      ((plan cls sync now hc perm region target pinned free).block (j,t cls sync u j),
        seed (j,t cls sync u j)) := by
  have he := collisions cls sync now pinned free perm seed codec u
  rw [readout, recover_first cls hc _ he j, recover_position cls _ he j, assigned]
  simp only [key, view, decode_at, groupAt, order, t, leader_class, Equiv.apply_symm_apply]

/-- Specialization to observed marker values agreeing with the pinned tuple. -/
theorem recover_now (w : Fin r → A)
    (h : ∀ j, w j = H cls sync now pinned free perm seed codec j (t cls sync now j))
    (j : Fin r) :
    readout codec w j =
      ((plan cls sync now hc perm region target pinned free).block (j,t cls sync now j),
        seed (j,t cls sync now j)) := by
  have he : w = view (H cls sync now pinned free perm seed codec) (t cls sync now) := funext h
  rw [he]
  exact recover cls sync now pinned free perm seed codec hc region target now j

/-- Keep the prescribed current seeds when sampling all other components. -/
def lock (bands : Fin r → K) (fixed : Fin r → S) (sample : Fin r × K → S) (i : Fin r × K) :=
  if i.2 = bands i.1 then fixed i.1 else sample i

omit [Fintype C] in
theorem lock_off (bands : Fin r → K) (fixed : Fin r → S) (i : Fin r × K)
    (h : i.2 ≠ bands i.1) : lock bands fixed seed i = seed i := by
  simp only [lock, h, ↓reduceIte]

theorem locked (fixed : Fin r → S) :
    view (H cls sync now pinned free perm (lock (t cls sync now) fixed seed) codec)
      (t cls sync now) =
    fun j => codec (pinned (cls j),perm (j,t cls sync now j),fixed j) := by
  funext j
  simp only [view, H, group_now, lock, ↓reduceIte]

#print axioms sync_t
#print axioms group_eq_iff
#print axioms group_injective
#print axioms group_now
#print axioms decode_at
#print axioms decode_now
#print axioms separate
#print axioms collisions
#print axioms recover
#print axioms recover_now
#print axioms lock_off
#print axioms locked
end Dasef.Layout.History
