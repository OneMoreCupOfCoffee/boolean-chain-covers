import PrefixPay
import CentralTiles

/-! A finite collection of actual central tiles costs at most one
permutation per tile. The same permutation works for every member. -/
noncomputable section
namespace Dasef.Prefix
open Finset Corner Gross
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t)

theorem central (b : Central.Tile F) :
    ∃ π, ∀ x, Central.member F b x → covers π x := by
  obtain ⟨π,hπ⟩ := tile (F b.1).c.d b.2.1
    (Decode.seed p.s.reg ((F b.1).c.d.base b.2.1)) p.s.table b.2.2
  refine ⟨π,?_⟩
  rintro x ⟨z,rfl,hz,hy⟩
  exact hπ z hz hy

theorem charge (E : Finset (Central.Tile F)) :
    ∃ P : Finset (Equiv.Perm (Fin n)), P.card ≤ E.card ∧
      ∀ b ∈ E, ∃ π ∈ P, ∀ x, Central.member F b x → covers π x :=
  pay E (Central.member F) (central F)

#print axioms central
#print axioms charge
end Dasef.Prefix
