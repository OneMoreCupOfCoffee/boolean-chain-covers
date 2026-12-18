import ChainBand

/-! A neighborhood of the pivot in the full free cube.
These comparison ranks may extend beyond the original band. -/
namespace Dasef.Outer
open Finset Chains

def near (b : Band) (L : ℕ) :=
  univ.filter fun z : Finset (Fin b.f) => b.pivot ≤ z.card + L ∧ z.card ≤ b.pivot + L

theorem mem_near (b : Band) (L : ℕ) (z : Finset (Fin b.f)) :
    z ∈ near b L ↔ b.pivot ≤ z.card + L ∧ z.card ≤ b.pivot + L := by
  simp [near]

#print axioms mem_near
end Dasef.Outer
