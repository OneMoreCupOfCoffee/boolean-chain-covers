import LayoutSchedule
import Operations
import RealFactors

/-! Regroup the earlier factors by noncurrent slot. The slots are
retained even if none of their members is earlier. -/
noncomputable section
namespace Dasef.Packing
open Finset Layout Schedule Realization Projection Words
open scoped Classical
variable {r K : ℕ} {C G A Ω : Type} [Fintype C]
  (cls : Fin r → C) (sync : Fin r → Equiv.Perm (Fin K)) (pinT : C → Fin K)
  (t : Fin r → Fin K)

abbrev Member (s : FreeSlot pinT) :=
  {i : Index r K // i.2 < t i.1 ∧ slot cls sync pinT i = .inr s}

abbrev Members := Σ s, Member cls sync pinT t s

def index (m : Members cls sync pinT t) : Index r K := m.2.val

theorem inj : Function.Injective (index cls sync pinT t) := by
  rintro ⟨s,⟨i,hi⟩⟩ ⟨s',⟨j,hj⟩⟩ (he : i = j)
  subst j
  have hs := Sum.inr.inj (hi.2.symm.trans hj.2)
  subst s'
  rfl

theorem enumerate (ht : ∀ j, sync j (t j) = pinT (cls j))
    (F : Index r K → ℝ) :
    (∏ i ∈ univ.filter (fun i : Index r K => i.2 < t i.1), F i) =
      ∏ m, F (index cls sync pinT t m) := by
  symm
  refine prod_bij (fun m _ => index cls sync pinT t m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m _
    exact mem_filter.mpr ⟨mem_univ _,m.2.property.1⟩
  · exact fun _ _ _ _ he => inj _ _ _ _ he
  · intro i hi
    have hl := (mem_filter.mp hi).2
    have hn : sync i.1 i.2 ≠ pinT (cls i.1) := by
      rw [← ht]
      exact fun he => hl.ne ((sync i.1).injective he)
    obtain ⟨s,hs⟩ := free_slot cls sync pinT i hn
    exact ⟨⟨s,⟨i,hl,hs⟩⟩, mem_univ _, rfl⟩

/-- Before the random permutation at s, distinct members occupy distinct
positions. This injection is independent of the word and permutations. -/
def slots (s : FreeSlot pinT) : Member cls sync pinT t s ↪ Fin r where
  toFun m := position cls m.val.1
  inj' := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ (he : position cls i.1 = position cls j.1)
    apply Subtype.ext
    apply (member cls sync pinT).injective
    change (⟨slot cls sync pinT i,position cls i.1⟩ : Σ _ : Slot pinT, Fin r) =
      ⟨slot cls sync pinT j,position cls j.1⟩
    rw [hi.2,hj.2,he]

variable (hc : Function.Surjective cls) (perm : Index r K → Equiv.Perm (Fin r))
    (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)
    (pinned : C ↪ G) (free : FreeSlot pinT ↪ Pinned.Free pinned)

def assignment : Assignment (Pinned.Free pinned) (Fin r) (Member cls sync pinT t) :=
  (free, fun s => (slots cls sync pinT t s).trans
    (order cls sync hc perm ((Restriction.split (pin pinT)) (.inr s))).toEmbedding)

/-- A pair from the allowed or excluded half of the table is relabelled
to its physical group and subblock. -/
def physical (b : Block (Pinned.Free pinned) C (Fin r)) : G × Fin r :=
  Sum.elim (fun x => (x.1.val,x.2)) (fun x => (pinned x.1,x.2)) b

theorem placed (m : Members cls sync pinT t) :
    physical pinned (.inl (place (assignment cls sync pinT t hc perm pinned free) m)) =
    (plan cls sync pinT hc perm region target pinned free).block (index cls sync pinT t m) := by
  rcases m with ⟨s,⟨i,hi⟩⟩
  change _ = (plan cls sync pinT hc perm region target pinned free).block i
  unfold plan
  rw [scheduled_block]
  change _ = (Pinned.extend pinned free (slot cls sync pinT i),
    order cls sync hc perm ((Restriction.split (pin pinT)) (slot cls sync pinT i)) (position cls i.1))
  rw [hi.2]
  rfl

def operation (w : ℕ) (_ : Unit) (m : Members cls sync pinT t) :=
  (left (index cls sync pinT t m).1, right (index cls sync pinT t m).1,w)

variable [Fintype Ω] [Fintype G] [DecidableEq G]

/-- The product in the physical tile bound is the one in raw_tail on
this actual placement. No valid-block or positive-numerator assumption. -/
theorem earlier_eq (ht : ∀ j, sync j (t j) = pinT (cls j)) (w : ℕ) :
    let d := plan cls sync pinT hc perm region target pinned free
    let draw : Draw (Pinned.Free pinned) (Fin r) (fun _ : Unit => Member cls sync pinT t) :=
      ⟨(), assignment cls sync pinT t hc perm pinned free⟩
    earlierProduct d t w =
      ∏ b, Ratios.factor (Realization.tally d (physical pinned b))
        (Ratios.operation C (M := fun _ : Unit => Member cls sync pinT t)
          (operation cls sync pinT t w) draw b) := by
  intro d draw
  rw [Ratios.product_moves C (M := fun _ : Unit => Member cls sync pinT t)
    (operation cls sync pinT t w) draw (fun b => Realization.tally d (physical pinned b))]
  rw [earlierProduct, enumerate cls sync pinT t ht]
  refine prod_congr rfl fun m _ => ?_
  rw [placed cls sync pinT t hc perm region target pinned free m]
  rfl

#print axioms inj
#print axioms enumerate
#print axioms placed
#print axioms earlier_eq
end Dasef.Packing
