import Designation

/-! Sequential boundary choices, including repeated residue increments. -/
noncomputable section
namespace Dasef.Path
open Finset Designation
variable {Z : Type} [DecidableEq Z] (m : Z → Marker)

/-- One step chooses a site still carrying the higher label and changes it.
An empty choice contributes zero, even if it occurs after the desired tile. -/
def play (g : MarkerState m → ℝ) : List Z → MarkerState m → ℝ
  | [], X => g X
  | z :: zs, X => draw (univ \ X z) fun i =>
      play g zs (Function.update X z (insert i (X z)))

variable [Fintype Z]

/-- A separate process for each residue is equivalent to running the given
chronological list. No assumption of independence of the initial states. -/
theorem separate (g : ∀ z, Finset (Fin (m z).f) → ℝ) (zs : List Z) (X : MarkerState m) :
    play m (fun s => ∏ z, g z (s z)) zs X =
      ∏ z, moves (g z) (zs.count z) (X z) := by
  induction zs generalizing X with
  | nil => simp [play, moves]
  | cons z zs ih =>
    rw [play, ← mul_prod_erase univ _ (mem_univ z), List.count_cons_self, moves, draw, draw,
      div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [ih, ← mul_prod_erase univ _ (mem_univ z), Function.update_self]
    congr 1
    refine prod_congr rfl fun y hy => ?_
    have h := (mem_erase.mp hy).1
    rw [Function.update_of_ne h, List.count_cons_of_ne (Ne.symm h)]

def follow (before after : List Z) (X : MarkerState m) : ℝ :=
  play m (fun Y => if Y = (fun z => (m z).A)
                   then play m (fun _ => 1) after Y else 0) before X

theorem marker_law (before after : List Z)
    (hu : ∀ z, before.count z = (m z).u) (hv : ∀ z, after.count z = (m z).v)
    (X : MarkerState m) :
    follow m before after X = ∏ z, (m z).mass (X z) := by
  let g := fun z (s : Finset (Fin (m z).f)) =>
    if s = (m z).A then moves (fun _ => 1) (m z).v s else 0
  have test (Y : MarkerState m) :
      (if Y = (fun z => (m z).A) then play m (fun _ => 1) after Y else 0) =
      ∏ z, g z (Y z) := by
    split
    next h =>
      have hs := separate m (fun _ _ => 1) after Y
      simp only [prod_const_one, hv] at hs
      rw [hs]
      exact prod_congr rfl fun z _ => (ite_eq_left (congrFun h z)).symm
    next h =>
      have hex : ∃ z, Y z ≠ (m z).A := by
        by_contra! he
        exact h (funext he)
      obtain ⟨z,hz⟩ := hex
      exact (prod_eq_zero (mem_univ z) (ite_eq_right hz : g z (Y z) = 0)).symm
  unfold follow
  rw [funext test, separate]
  refine prod_congr rfl fun z _ => ?_
  rw [hu]
  rfl

#print axioms separate
#print axioms marker_law
end Dasef.Path
