import Layout
import Restriction

/-!
# Physical subblocks of synchronized cut and band pairs

Every class has one present synchronized index. All other class-index
pairs are the free slots for the conditional injection. The member's
position is the number of smaller cuts of the same class.
-/

noncomputable section
namespace Dasef.Layout.Schedule
open Finset Words
open scoped Classical

variable {Ω C K G A : Type} {r : ℕ} (cls : Fin r → C)

def before (j : Fin r) := univ.filter fun l => cls l = cls j ∧ l < j

def position (j : Fin r) : Fin r :=
  ⟨(before cls j).card, by
    have h : before cls j ⊂ univ := by
      refine ⟨subset_univ _,fun he => ?_⟩
      have := (mem_filter.mp (he (mem_univ j))).2.2
      exact lt_irrefl j this
    simpa using card_lt_card h⟩

theorem ordered {j l : Fin r} (h : cls j = cls l) (hlt : j < l) :
    position cls j < position cls l := by
  change (before cls j).card < (before cls l).card
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,he,hle⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,he.trans h,hle.trans hlt⟩
  · intro he
    have hj : j ∈ before cls l := mem_filter.mpr ⟨mem_univ _,h,hlt⟩
    exact lt_irrefl j (mem_filter.mp (he hj)).2.2

theorem position_inj {j l : Fin r} (h : cls j = cls l)
    (hp : position cls j = position cls l) : j = l := by
  rcases lt_trichotomy j l with hj | hj | hj
  · exact ((ordered cls h hj).ne hp).elim
  · exact hj
  · exact ((ordered cls h.symm hj).ne hp.symm).elim

variable (sync : Fin r → Equiv.Perm K) (t : C → K)

/-- The one pinned slot of each class. -/
def pin : C ↪ C × K := ⟨fun c => (c,t c),fun _ _ h => congrArg Prod.fst h⟩

abbrev FreeSlot := Pinned.Free (pin t)
abbrev Slot := C ⊕ FreeSlot t

section
variable [Fintype C]

def slot (i : Fin r × K) : Slot t :=
  (Restriction.split (pin t)).symm (cls i.1, sync i.1 i.2)

theorem slot_iff (i : Fin r × K) (c : C) :
    slot cls sync t i = .inl c ↔ cls i.1 = c ∧ sync i.1 i.2 = t c := by
  rw [slot, Equiv.symm_apply_eq]
  change (cls i.1,sync i.1 i.2) = (c,t c) ↔ _
  simp only [Prod.mk.injEq]

theorem free_slot (i : Fin r × K) (h : sync i.1 i.2 ≠ t (cls i.1)) :
    ∃ x, slot cls sync t i = .inr x := by
  cases e : slot cls sync t i with
  | inr x => exact ⟨x,rfl⟩
  | inl c =>
    obtain ⟨hc,he⟩ := (slot_iff cls sync t i c).mp e
    exact (h (hc.symm ▸ he)).elim

/-- Pad each slot to r positions before applying its leader's permutation.
Only the actual members occur in the image. -/
def member : (Fin r × K) ↪ (Σ _ : Slot t, Fin r) where
  toFun i := ⟨slot cls sync t i,position cls i.1⟩
  inj' := by
    rintro ⟨j,k⟩ ⟨l,u⟩ h
    have hs : slot cls sync t (j,k) = slot cls sync t (l,u) := congrArg Sigma.fst h
    have hp : position cls j = position cls l :=
      congrArg (fun x : Σ _ : Slot t, Fin r => x.2) h
    have he : (cls j,sync j k) = (cls l,sync l u) :=
      (Restriction.split (pin t)).symm.injective hs
    have hj := position_inj cls (congrArg Prod.fst he) hp
    subst l
    rw [(sync j).injective (congrArg Prod.snd he)]

end

variable (hc : Function.Surjective cls)

include hc in
private theorem nonempty (c : C) : (univ.filter fun j => cls j = c).Nonempty := by
  obtain ⟨j,hj⟩ := hc c
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

def leader (c : C) := (univ.filter fun j => cls j = c).min' (nonempty cls hc c)

theorem leader_class (c : C) : cls (leader cls hc c) = c :=
  (mem_filter.mp (min'_mem _ (nonempty cls hc c))).2

theorem leader_le (j : Fin r) : leader cls hc (cls j) ≤ j :=
  min'_le (univ.filter fun l => cls l = cls j) j (mem_filter.mpr ⟨mem_univ _,rfl⟩)

variable (perm : Fin r × K → Equiv.Perm (Fin r))

/-- Retrieve the component at the actual band of the least class member. -/
def order (s : C × K) : Equiv.Perm (Fin r) :=
  let j := leader cls hc s.1
  perm (j,(sync j).symm s.2)

variable [Fintype C] (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)
    (pinned : C ↪ G) (free : FreeSlot t ↪ Pinned.Free pinned)

def plan : Plan Ω (Fin r × K) G (Fin r) A r :=
  scheduled (M := fun _ => Fin r) region Prod.fst target pinned free
    (fun s => (order cls sync hc perm ((Restriction.split (pin t)) s)).toEmbedding)
    (member cls sync t)

theorem assigned (i : Fin r × K) :
    (plan cls sync t hc perm region target pinned free).block i =
      (Pinned.extend pinned free (slot cls sync t i),
        order cls sync hc perm (cls i.1,sync i.1 i.2) (position cls i.1)) := by
  simp only [plan, scheduled_block, member, Function.Embedding.coeFn_mk, slot,
    Equiv.apply_symm_apply]

theorem current_group (i : Fin r × K) (h : sync i.1 i.2 = t (cls i.1)) :
    ((plan cls sync t hc perm region target pinned free).block i).1 = pinned (cls i.1) := by
  rw [assigned, (slot_iff cls sync t i (cls i.1)).mpr ⟨rfl,h⟩]
  rfl

theorem free_group (i : Fin r × K) (h : sync i.1 i.2 ≠ t (cls i.1)) :
    ((plan cls sync t hc perm region target pinned free).block i).1 ∉ Set.range pinned := by
  obtain ⟨x,hx⟩ := free_slot cls sync t i h
  rw [assigned, hx]
  exact (free x).property

theorem distinct_blocks {i i' : Fin r × K} (h : i ≠ i') :
    (plan cls sync t hc perm region target pinned free).block i ≠
      (plan cls sync t hc perm region target pinned free).block i' :=
  fun he => h ((plan cls sync t hc perm region target pinned free).block.injective he)

#print axioms ordered
#print axioms position_inj
#print axioms slot_iff
#print axioms free_slot
#print axioms leader_class
#print axioms leader_le
#print axioms assigned
#print axioms current_group
#print axioms free_group
#print axioms distinct_blocks
end Dasef.Layout.Schedule
