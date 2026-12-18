import PackingLaw

/-! Combine the exact placement law with the earlier product. The physical
target is held fixed and no average is conditioned on the success of a move. -/
noncomputable section
namespace Dasef.Packing
open Finset Layout Schedule Realization Projection Words Restriction
open scoped Classical
variable {r K : ℕ} {C G A Ω : Type} [Fintype C] [Fintype Ω]
  (cls : Fin r → C) (sync : Fin r → Equiv.Perm (Fin K)) (pinT : C → Fin K)
  (t : Fin r → Fin K) (hc : Function.Surjective cls)
  (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)
  (pinned : C ↪ G)

def rowCount {R : Type} (regions : Ω → Region r A G R) (word : Ω → Letter r)
    (b : G × R) (x : Letter r) : ℕ :=
  (univ.filter fun i => regions i = .inr (.inl b) ∧ word i = x).card

def cellCounts (b : Block (Pinned.Free pinned) C (Fin r)) : Letter r → ℕ :=
  rowCount region target (physical pinned b)

variable [Fintype G] [DecidableEq G]

def statistic (w : ℕ) (a : Assignment (Pinned.Free pinned) (Fin r) (Member cls sync pinT t)) :=
  let draw : Draw (Pinned.Free pinned) (Fin r) (fun _ : Unit => Member cls sync pinT t) :=
    ⟨(),a⟩
  ∏ b, Ratios.factor (cellCounts region target pinned b)
        (Ratios.operation C (M := fun _ : Unit => Member cls sync pinT t)
          (operation cls sync pinT t w) draw b)

theorem physical_average (ht : ∀ j, sync j (t j) = pinT (cls j)) (w : ℕ)
    (fixed : Fin r → Equiv.Perm (Fin r)) :
    mean (fun free : FreeSlot pinT ↪ Pinned.Free pinned =>
      mean fun u : Index r K → Equiv.Perm (Fin r) =>
        earlierProduct (plan cls sync pinT hc (keep t fixed u) region target pinned free) t w) =
    mean (statistic cls sync pinT t region target pinned w) := by
  refine Eq.trans ?_ (uniform_assignment cls sync pinT t hc pinned ht fixed
    (statistic cls sync pinT t region target pinned w))
  congr 1
  funext free
  congr 1
  funext u
  exact earlier_eq cls sync pinT t hc (keep t fixed u) region target pinned free ht w

#print axioms physical_average
end Dasef.Packing
