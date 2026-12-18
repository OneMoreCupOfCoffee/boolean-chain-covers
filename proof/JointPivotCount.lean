import JointPivotWord
import JointScheduleSync
import PartitionIndex

/-! A set of covered tiles with one band vector per cell injects
into the synchronized cell tuples of a fixed schedule. -/
noncomputable section
namespace Dasef.Joint
open Corner Gross Central
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Prepared r K n T ε}
    (F : ∀ t, Family p t) (hl : 0 < length T K n) (π : Equiv.Perm (Fin n))
    (c : Setoid (Fin r)) (z : Shared.Universe K n c)
include hl

theorem pivot_card {Y : Type} [Fintype Y] (a : Y → Tile F) (hi : Function.Injective a)
    (hπ : ∀ u x, member F (a u) x → Prefix.covers π x)
    (hs : ∀ u, Mix.agree (Shared.index c) (Shared.surj c) (a u).1 z.2.1)
    (hb : ∀ u v, (a u).1 = (a v).1 → bands F (a u) = bands F (a v)) :
    Fintype.card Y ≤ K ^ Partition.degree c := by
  let pick (u : Y) : Sync c z := ⟨(a u).1,hs u⟩
  have hinj : Function.Injective pick := by
    intro u v h
    have hcell : (a u).1 = (a v).1 := congrArg Subtype.val h
    exact hi (pivot_unique F hl π (a u) (a v) (hπ u) (hπ v) hcell (hb u v hcell))
  exact (Fintype.card_le_of_injective pick hinj).trans_eq (synchronized_count c z)

theorem pivot_count (E : Finset (Tile F))
    (hπ : ∀ a ∈ E, ∀ x, member F a x → Prefix.covers π x)
    (hs : ∀ a ∈ E, Mix.agree (Shared.index c) (Shared.surj c) a.1 z.2.1)
    (hb : ∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 → bands F a = bands F b) :
    E.card ≤ K ^ Partition.degree c := by
  rw [← Fintype.card_coe E]
  exact pivot_card F hl π c z (fun a : E => a.val) Subtype.val_injective
    (fun a => hπ _ a.property) (fun a => hs _ a.property)
    (fun a b => hb _ a.property _ b.property)

#print axioms pivot_card
#print axioms pivot_count
end Dasef.Joint
