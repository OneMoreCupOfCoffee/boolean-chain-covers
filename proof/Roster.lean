import OrientSelection
import CornerReady
import CornerGroup
import DriftReserve

/-! Enumerate every valid plan for each word before looking at the
orientation table. Even unused cut maps may be included. -/
noncomputable section
namespace Dasef.Roster
open Finset Layout Corner Realization Orient Words
open scoped Classical
variable {r K n w : ℕ} {A : Type}

abbrev Fixed (r K : ℕ) :=
  (Index r K ↪ Corner.Group K × Fin r) × (Index r K → Fin r) × (Fin r → Fin K)
abbrev Code (r K w : ℕ) := Fixed r K × (Fin r → Fin (w+1))
def plan (reg : LayoutMap n r K A) (x : Word n r) (c : Code r K w) :
    Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r :=
  ⟨reg,c.1.1,c.1.2.1,x⟩

abbrev ListAt (reg : LayoutMap n r K A) (w : ℕ) (x : Word n r) :=
  {c : Code r K w // valid (plan reg x c) c.1.2.2 w (fun i => (c.2 i).val)}

def target (reg : LayoutMap n r K A) (x : Word n r) (a : ListAt reg w x) :=
  plan reg x a.val
def cell (reg : LayoutMap n r K A) (x : Word n r) (a : ListAt reg w x) :=
  a.val.1.2.2
def offsets (reg : LayoutMap n r K A) (x : Word n r) (a : ListAt reg w x) (j : Fin r) :=
  (a.val.2 j).val

theorem ok (reg : LayoutMap n r K A) (w : ℕ) (x : Word n r) (a : ListAt reg w x) :
    valid (target reg x a) (cell reg x a) w (offsets reg x a) := a.property

theorem covers (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r)
    (t : Fin r → Fin K) (l : Fin r → ℕ) (hl : ∀ i, l i ≤ w)
    (h : valid d t w l) :
    ∃ a : ListAt d.region w d.target,
      target d.region d.target a = d ∧ cell d.region d.target a = t ∧
        offsets d.region d.target a = l :=
  ⟨⟨⟨⟨d.block,d.cut,t⟩,fun i => ⟨l i,Nat.lt_succ_of_le (hl i)⟩⟩,h⟩,rfl,rfl,rfl⟩

def coefficient (r K : ℕ) := Fintype.card (Fixed r K) * (r*K)

theorem count (reg : LayoutMap n r K A) (w : ℕ) (x : Word n r) :
    Fintype.card (Σ a : ListAt reg w x, Off (cell reg x a)) ≤ coefficient r K * (w+1)^r := by
  have h : Fintype.card (ListAt reg w x) ≤ Fintype.card (Fixed r K) * (w+1)^r := by
    refine (Fintype.card_le_of_injective (fun c : ListAt reg w x => c.val)
      Subtype.val_injective).trans_eq ?_
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [Fintype.card_sigma]
  have h' (a : ListAt reg w x) : Fintype.card (Off (cell reg x a)) ≤ r*K := by
    refine (Fintype.card_le_of_injective (fun j : Off (cell reg x a) => j.val)
      Subtype.val_injective).trans_eq ?_
    simp [Index]
  refine (sum_le_sum (fun a _ => h' a)).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, coefficient, mul_right_comm _ (r*K)]
  exact Nat.mul_le_mul_right _ h

#print axioms ok
#print axioms covers
#print axioms count
end Dasef.Roster
