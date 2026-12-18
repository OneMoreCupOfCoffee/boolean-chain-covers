import PrefixPay

/-! On one permutation the cumulative ranks identify a word uniquely,
including empty cuts, repeated cuts and the one-letter alphabet. -/
noncomputable section
namespace Dasef.Joint
open Corner
variable {n r : ℕ} {π : Equiv.Perm (Fin n)} {x y : Word n r}

theorem covered_le (hx : Prefix.covers π x) (hy : Prefix.covers π y)
    (hr : ∀ i, Fibre.initial (Layers.tally y) i ≤ Fibre.initial (Layers.tally x) i)
    (u : Fin n) : (x u).val ≤ (y u).val := by
  by_contra hn
  have hj : (y u).val < r := by
    have := (x u).isLt
    omega
  let i : Fin r := ⟨(y u).val,hj⟩
  have hu := (hy i u).mp le_rfl
  exact hn ((hx i u).mpr (hu.trans_le (hr i)))

theorem covered_unique (hx : Prefix.covers π x) (hy : Prefix.covers π y)
    (hr : ∀ i, Fibre.initial (Layers.tally x) i = Fibre.initial (Layers.tally y) i) :
    x = y := by
  funext u
  exact Fin.ext (le_antisymm (covered_le hx hy (fun i => (hr i).ge) u)
    (covered_le hy hx (fun i => (hr i).le) u))

#print axioms covered_le
#print axioms covered_unique
end Dasef.Joint
