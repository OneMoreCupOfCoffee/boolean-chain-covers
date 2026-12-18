import PackingMean

/-! The mixture of actual synchronized schedules has the same earlier
statistic as the joint draw of a packing and its uniform assignment. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Realization Projection Words Restriction Packing
open scoped Classical

variable {r K : ℕ} {C G A Ω P : Type} [Fintype C]
  (cls : Fin r → C) (sync : P → Fin r → Equiv.Perm (Fin K)) (pinT : C → Fin K)
  (t : Fin r → Fin K) (hc : Function.Surjective cls)
  (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)
  (pinned : C ↪ G)

abbrev move (p : P) := Member cls (sync p) pinT t

def op (w : ℕ) (p : P) (m : Σ s, move cls sync pinT t p s) :=
  Packing.operation cls (sync p) pinT t w () m

variable [Fintype G] [DecidableEq G] [Fintype Ω]

theorem joint_product (p : P) (w : ℕ)
    (a : Assignment (Pinned.Free pinned) (Fin r) (move cls sync pinT t p)) :
    let d : Draw (Pinned.Free pinned) (Fin r) (move cls sync pinT t) := ⟨p,a⟩
    statistic cls (sync p) pinT t region target pinned w a =
      ∏ b, Ratios.factor (cellCounts region target pinned b)
        (Ratios.operation C (M := move cls sync pinT t) (op cls sync pinT t w) d b) := by
  intro d
  unfold statistic
  dsimp only
  rw [Ratios.product_moves, Ratios.product_moves]
  rfl

variable [Fintype P]

/-- No assumption on the mixing weights for this identity. They must be
chosen independently of the word for the application to a random layer. -/
theorem joint_average (ht : ∀ p j, sync p j (t j) = pinT (cls j))
    (w : ℕ) (fixed : Fin r → Equiv.Perm (Fin r)) (q : P → ℝ) :
    (∑ p, q p * mean (fun free : FreeSlot pinT ↪ Pinned.Free pinned =>
      mean fun u : Index r K → Equiv.Perm (Fin r) =>
        earlierProduct (plan cls (sync p) pinT hc (keep t fixed u) region target pinned free) t w))
    = ∑ d, weights (Pinned.Free pinned) (Fin r) (move cls sync pinT t) q d *
        ∏ b, Ratios.factor (cellCounts region target pinned b)
          (Ratios.operation C (M := move cls sync pinT t) (op cls sync pinT t w) d b) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [physical_average cls (sync p) pinT t hc region target pinned (ht p) w fixed]
  rw [mean,div_eq_mul_inv,mul_comm _ (_⁻¹),← mul_assoc,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  exact congrArg (fun x => weights (Pinned.Free pinned) (Fin r) (move cls sync pinT t) q
    ⟨p,a⟩ * x) (joint_product cls sync pinT t region target pinned p w a)

#print axioms joint_product
#print axioms joint_average
end Dasef.Mix
