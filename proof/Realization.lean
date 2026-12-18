import ChainBand
import LayoutCounts
import BandShiftComplete
import TargetPick
import Updates

/-! Instantiate the block and marker data from the letter sets of a given
target word. The feasibility checks are numerical comparisons on those sites. -/
noncomputable section
namespace Dasef.Realization
open Finset Words Layout Designation BandShift Chains Dasef.Path
open scoped Classical
variable {r K : ℕ} {Ω G R A : Type} [Fintype Ω]

abbrev Index (r K : ℕ) := Fin r × Fin K
variable (d : Plan Ω (Index r K) G R A r)
  (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)

def selected (i : Index r K) : Finset (Fin (d.bf i)) :=
  decode (d.cut i) (fun x => d.target (d.blockSite (k := d.bf) (fun _ => rfl) i x).val)

theorem size_selected (i : Index r K) :
    (selected d i).card = (univ.filter fun x =>
      d.region x = .inr (.inl (d.block i)) ∧ d.target x = left (d.cut i)).card := by
  let e := d.blockSite (k := d.bf) (fun _ => rfl) i
  unfold selected decode
  refine card_bij (fun x _ => (e x).val) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(e x).property.1,(mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact e.injective (Subtype.ext he)
  · intro y hy
    have h := (mem_filter.mp hy).2
    obtain ⟨x,hx⟩ := e.surjective ⟨y,h.1,Or.inl h.2⟩
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val hx⟩
    change d.target (e x).val = _
    rw [hx]
    exact h.2

def prior (i : Index r K) : ℕ :=
  (if i.2 < t i.1 then w else 0) + offset t l i

def valid : Prop := ∀ i,
  prior t w l i ≤ (selected d i).card ∧
  (selected d i).card - prior t w l i + w ≤ d.bf i

variable (h : valid d t w l)
def band (h : valid d t w l) (i : Index r K) : Band :=
  ⟨d.bf i,(selected d i).card - prior t w l i,w,(h i).2⟩

variable (D : ∀ i, SCD (band d t w l h i).cube)

/-- A block can use any oriented symmetric decomposition on its cube. -/
def blocks (i : Index r K) : Block :=
  let b := band d t w l h i
  b.block (D i) (if i.2 < t i.1 then .earlier (selected d i)
    else if t i.1 < i.2 then .later (selected d i)
    else .current (b.owner (D i) (selected d i)))

theorem block_size (i : Index r K) : d.bf i = (blocks d t w l h D i).f := rfl

theorem count (i : Index r K) : (selected d i).card =
    (blocks d t w l h D i).k + (if i.2 < t i.1 then w else 0) + offset t l i := by
  rw [add_assoc]
  exact start_count _ (prior t w l i) _ (h i).1 rfl

theorem current_rank (hl : ∀ j, l j ≤ w) (j : Fin r) :
    let i := (j,t j)
    let b := blocks d t w l h D i
    b.k ≤ (selected d i).card ∧ (selected d i).card ≤ b.k + b.w := by
  have he := count d t w l h D (j,t j)
  simp only [not_lt.mpr le_rfl, ↓reduceIte, add_zero, offset] at he
  dsimp only
  rw [he]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (hl _) _⟩

variable [AddCommGroup A] [DecidableEq A] (H : Fin r → Fin K → A)

def marks : Tag r A → Marker :=
  d.marks (fun z => earlierCount (H z.1) (t z.1) z.2)
    (fun z => times H z.1 z.2 (t z.1).val (K-1-(t z.1).val))

def atlas : Atlas Ω d.Frozen r A (marks d t H) (blocks d t w l h D) :=
  d.atlas (fun _ => rfl) (block_size d t w l h D)

theorem read_main (i : Index r K) :
    ((atlas d t w l h D H).read d.target).2 i = selected d i := rfl

theorem request (i : Index r K) :
    (blocks d t w l h D i).request =
      identify (blocks d t w l h D i) i.2 (t i.1)
        (((atlas d t w l h D H).read d.target).2 i) := rfl

theorem read_marker (z : Tag r A) :
    ((atlas d t w l h D H).read d.target).1 z = (marks d t H z).A := rfl

#print axioms size_selected
#print axioms block_size
#print axioms count
#print axioms current_rank
#print axioms read_main
#print axioms request
#print axioms read_marker
end Dasef.Realization
