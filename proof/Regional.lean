import Conditional

noncomputable section
namespace Dasef.Conditional
open Finset Layers Designation Designation.Block
variable {C I : Type} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

private def rows (s : I → ℕ) (T : I → C → ℕ) :
    {w // table s w = T} ≃ (∀ i, Row (s i) (T i)) where
  toFun w i := ⟨fun j => w.1 ⟨i,j⟩, congrFun w.2 i⟩
  invFun u := ⟨fun x => (u x.1).1 x.2, funext fun b => (u b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each g can be a residue-test indicator or the constant function one
on an ignored region. The identity is valid even on an empty fibre. -/
theorem joint (s : I → ℕ) (T : I → C → ℕ) (cut : I → Finset C)
    (g : ∀ i, Finset (Fin (s i)) → ℝ) :
    (∑ w : {w // table s w = T}, ∏ i, g i (sites (cut i) (fun j => w.1 ⟨i,j⟩))) =
    (Fintype.card {w // table s w = T} : ℝ) *
      ∏ i, draw (rank (s i) (∑ c ∈ cut i, T i c)) (g i) := by
  let f := fun i (w : Row (s i) (T i)) => g i (sites (cut i) w.1)
  have hr : ∀ i, (∑ w, f i w) = (Fintype.card (Row (s i) (T i)) : ℝ) *
      draw (rank (s i) (∑ c ∈ cut i, T i c)) (g i) :=
    fun i => row_sum (T i) (cut i) (g i)
  have hu := Equiv.sum_comp (rows s T) (fun u => ∏ i, f i (u i))
  rw [Fintype.card_congr (rows s T), Fintype.card_pi, Nat.cast_prod, ← prod_mul_distrib]
  exact hu.trans ((Fintype.prod_sum f).symm.trans (prod_congr rfl fun i _ => hr i))

#print axioms joint
end Dasef.Conditional
