import JointOrder
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Erase all target requests before sampling. The target enters as
an event on the resulting full outcomes, including the lower and upper
endpoints that lie outside a selected piece. -/
noncomputable section
namespace Dasef.Joint
open Finset Chains Designation Dasef.Path
open scoped Classical

variable {r K : ℕ}
abbrev Ix (r K : ℕ) := Fin r × Fin K

def clear (P : Ix r K → Block) (i : Ix r K) : Block :=
  { P i with request := .later ∅ }

def accepts (p : Block) (b t : Fin K) (Y : Finset (Fin p.f)) (s : Pick p) : Prop :=
  if b < t then s.2.2 = Y else if t < b then s.2.1 = Y else s.1 = p.owner Y

theorem match_one (p : Block) (b t : Fin K) (Y : Finset (Fin p.f)) (s : Pick p) :
    matchesTile p b t Y s = if accepts p b t Y s then 1 else 0 := by
  unfold matchesTile accepts
  by_cases h : b < t
  · simp [h]
  by_cases hh : t < b <;> simp [h,hh]

variable (P : Ix r K → Block) (t : Fin r → Fin K) (Y : BlockState P)

def asks (s : Picks P) := ∀ i, accepts (P i) i.2 (t i.1) (Y i) (s i)

theorem match_all (s : Picks P) :
    (∏ i, matchesTile (P i) i.2 (t i.1) (Y i) (s i)) =
      if asks P t Y s then 1 else 0 := by
  simp only [match_one,Fintype.prod_ite_zero,prod_const_one,asks]
  split
  · exact (ite_eq_left ‹_›).symm
  · exact (ite_eq_right ‹_›).symm

theorem draw_eq (X : BlockState P) (h : ∀ i, (X i).card = (P i).k) :
    tileDraw P t Y X = ∑ z, weight (clear P) z *
      (if asks (clear P) t Y z.1 then 1 else 0) := by
  rw [tileDraw,ite_eq_left h,
    weighted (clear P) (fun s => if asks (clear P) t Y s then 1 else 0)]
  simp only [match_all]
  rfl

theorem forced (z : Completion P) (hz : 0 < weight P z) (h : asks P t Y z.1)
    (i : Ix r K) (hy : i.2 = t i.1 → (P i).k ≤ (Y i).card ∧
      (Y i).card ≤ (P i).k + (P i).w) :
    initial (z.2 i) (Y i).card = Y i := by
  obtain ⟨hl,hu,hp⟩ := support P z hz i
  have ha := h i
  unfold accepts at ha
  split at ha
  · rw [← ha,← hu,initial_card _ (P i).feasible]
  split at ha
  · rw [← ha,← hl,initial_card _ (Nat.le_trans (Nat.le_add_right _ _) (P i).feasible)]
  have e : i.2 = t i.1 := by omega
  exact hp _ ((mem_piece _ _ _).mpr ⟨(hy e).1,(hy e).2,ha.symm⟩)

#print axioms match_one
#print axioms match_all
#print axioms draw_eq
#print axioms forced
end Dasef.Joint
