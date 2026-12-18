import MixDisplacement
import Residual

/-! An ordered list of one unit per earlier marker, with no assumptions
about which cuts contribute. Each transfer is from right to left. -/
noncomputable section
namespace Dasef.Drift
open Finset Words Ratios
variable {r K : ℕ} (t : Fin r → Fin K)

def steps := ∑ j, (t j).val

theorem length_le : steps t ≤ r*K := by
  refine (sum_le_sum (s := univ) (fun j _ => (t j).isLt.le)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

def order : Fin (steps t) ≃ (Σ j, Fin (t j).val) :=
  (Fintype.equivFinOfCardEq (by simp [steps] :
    Fintype.card (Σ j, Fin (t j).val) = steps t)).symm

def used (k : ℕ) (c : Letter r) : ℤ :=
  ∑ z : Fin (steps t), if z.val < k then Mix.delta 1 (order t z).1 c else 0

theorem used_all (c : Letter r) : used t (steps t) c = Mix.total t 1 c := by
  simp only [used, Fin.isLt, ↓reduceIte]
  rw [Equiv.sum_comp (order t) (fun i => Mix.delta 1 i.1 c), Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, Mix.total, Finset.sum_apply, Pi.smul_apply]

theorem used_step (k : ℕ) (hk : k < steps t) (c : Letter r) :
    used t (k+1) c = used t k c + Mix.delta 1 (order t ⟨k,hk⟩).1 c := by
  have he (z : Fin (steps t)) :
      (if z.val < k+1 then Mix.delta 1 (order t z).1 c else 0) =
      (if z.val < k then Mix.delta 1 (order t z).1 c else 0) +
      (if z = ⟨k,hk⟩ then Mix.delta 1 (order t ⟨k,hk⟩).1 c else 0) := by
    by_cases hz : z = ⟨k,hk⟩
    · subst z
      simp
    · have hne : z.val ≠ k := fun h => hz (Fin.ext h)
      have hh : z.val < k+1 ↔ z.val < k := by omega
      simp [hh, hz]
  unfold used
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

theorem used_bound (k : ℕ) (c : Letter r) : |used t k c| ≤ (steps t : ℤ) := by
  unfold used
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (steps t), (1:ℤ) := by
      refine sum_le_sum fun z _ => ?_
      unfold Mix.delta
      split_ifs <;> norm_num
    _ = _ := by simp

variable (start : Letter r → ℕ)
def path (k : ℕ) (c : Letter r) : ℕ := ((start c : ℤ) - used t k c).toNat

theorem path_zero : path t start 0 = start := by
  funext c
  simp [path, used]

theorem path_cast (hs : ∀ c, steps t ≤ start c) (k : ℕ) (c : Letter r) :
    (path t start k c : ℤ) = (start c : ℤ) - used t k c := by
  have h := (abs_le.mp (used_bound t k c)).2
  exact Int.toNat_of_nonneg (by have := hs c; omega)

theorem unit_steps (hs : ∀ c, steps t ≤ start c) (k : ℕ) (hk : k < steps t) :
    ∃ i j, Fits (path t start k) (path t start (k+1)) (some (i,j,1)) := by
  let j := (order t ⟨k,hk⟩).1
  have h (c : Letter r) :
      (path t start (k+1) c : ℤ) = (path t start k c : ℤ) - Mix.delta 1 j c := by
    rw [path_cast t start hs, used_step t k hk, path_cast t start hs]
    exact (sub_sub _ _ _).symm
  have hr := h (right j)
  have hl := h (left j)
  simp only [Mix.delta, distinct j, (distinct j).symm, ↓reduceIte, Nat.cast_one] at hr hl
  refine ⟨right j, left j, (distinct j).symm, by omega, by omega, by omega, ?_⟩
  intro c h₁ h₂
  have hc := h c
  simp only [Mix.delta,h₁,h₂,↓reduceIte] at hc
  omega

#print axioms length_le
#print axioms used_all
#print axioms used_step
#print axioms used_bound
#print axioms path_zero
#print axioms path_cast
#print axioms unit_steps
end Dasef.Drift
