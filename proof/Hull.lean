import HullFrame
import HullRead
import HullRanks

/-! The physical frame and its label rule for any family of representatives
with distinct masked bases. -/
noncomputable section
namespace Dasef.Hull
open Finset Corner Words Chains
open scoped Classical

variable {n r K : ℕ} {X A : Type} (reg : LayoutMap n r K A)
    (rule : Word n r → Fin r → Query r K)
    (hi : ∀ u, Function.Injective (fun i => (rule u i).1))
    (hstab : ∀ u v, (∀ k, (∀ j, k ∉ pool reg j) → u k = v k) → rule u = rule v)
    (x : X → Word n r) (B : X → Fin r → Band)
    (hf : ∀ a i, (B a i).f = (univ.filter fun k => k ∈ pool reg (rule (x a) i) ∧
      (x a k = left i ∨ x a k = right i)).card)
    (huniq : Function.Injective (fun a => Frame.mask (S := pool reg) (rule (x a)) (x a)))

theorem representative (a : X) :
    (frame reg rule hi x B hf).fill a (read (frame reg rule hi x B hf) a (x a)) = x a := by
  apply realize
  · exact fun i k => (marked reg rule x B hf a i k).2
  · exact fun _ => rfl

theorem base (a : X) :
    (frame reg rule hi x B hf).base a = Frame.mask (S := pool reg) (rule (x a)) (x a) := by
  have h := (frame reg rule hi x B hf).reset a (read (frame reg rule hi x B hf) a (x a))
  rw [representative] at h
  exact h.symm

def labeling : (frame reg rule hi x B hf).Labeling where
  rule := rule
  stable := hstab
  identifies a := by
    rw [base]
    exact hstab _ (x a) fun k hk => outside_mask (rule (x a)) (x a) k hk
  unique := by
    intro a b he
    rw [base,base] at he
    exact huniq he

include hi hstab hf huniq in
theorem build :
    ∃ d : Frame B (pool reg),
      (∃ L : d.Labeling, L.rule = rule) ∧
      (∀ a, d.block a = rule (x a)) ∧
      (∀ a, d.base a = Frame.mask (S := pool reg) (rule (x a)) (x a)) ∧
      (∀ a, ∃ p, d.fill a p = x a) :=
  ⟨frame reg rule hi x B hf, ⟨labeling reg rule hi hstab x B hf huniq,rfl⟩,
    block reg rule hi x B hf,base reg rule hi x B hf,
    fun a => ⟨_,representative reg rule hi x B hf a⟩⟩

#print axioms representative
#print axioms base
#print axioms build
end Dasef.Hull
