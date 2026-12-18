import Stock
import CornerGroup

/-! The missing upper count follows from the lower counts on the other letters.
All counts refer to the original physical word. -/
noncomputable section
namespace Dasef.Safe
open Finset Drift Corner Words
open scoped Classical
variable {n r : ℕ} {s : Finset (Fin n)} {x : Word n r}

def good (s : Finset (Fin n)) (x : Word n r) : Prop :=
  ∀ i : Letter r, (1-1/scale n)*s.card / ((r:ℝ)+1) ≤
    ((s.filter fun k => x k = i).card:ℝ)

theorem total (s : Finset (Fin n)) (x : Word n r) :
    ∑ i : Letter r, ((s.filter fun k => x k = i).card:ℝ) = s.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise (s := s) (t := univ)
    (f := x) (fun _ _ => mem_univ _)).symm

theorem bounds (h : good s x) (i : Letter r) :
    let c := ((s.filter fun k => x k = i).card : ℝ)
    let μ := (s.card:ℝ) / ((r:ℝ)+1)
    (-(μ / scale n)) ≤ c - μ ∧ c - μ ≤ (r:ℝ)*(μ / scale n) := by
  intro c μ
  let L := (1-1/scale n)*s.card / ((r:ℝ)+1)
  have hL : L = μ - μ/scale n := by unfold L μ; ring
  have hq : ((r:ℝ)+1)*μ = s.card := mul_div_cancel₀ _ (by positivity)
  have hs := total s x
  rw [← add_sum_erase _ _ (mem_univ i)] at hs
  have hsum : (r:ℝ)*L ≤
      ∑ j ∈ univ.erase i, ((s.filter fun k => x k = j).card:ℝ) := by
    have hc : (univ.erase i).card = r := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    calc
      _ = ∑ _j ∈ univ.erase i, L := by rw [sum_const,hc,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j _ => h j
  have hi : L ≤ c := h i
  rw [hL] at hi hsum
  change c + _ = _ at hs
  constructor <;> linarith

theorem deviation (h : good s x) (i : Letter r) :
    |((s.filter fun k => x k = i).card : ℝ) - (s.card:ℝ)/((r:ℝ)+1)| ≤
      (s.card:ℝ)/scale n := by
  have hp : 0 ≤ scale n := by unfold scale; positivity
  let μ := (s.card:ℝ)/((r:ℝ)+1)
  have hμ : 0 ≤ μ / scale n := by unfold μ; positivity
  have hr : 0 ≤ (r:ℝ)*(μ/scale n) := mul_nonneg (Nat.cast_nonneg _) hμ
  have he : ((r:ℝ)+1)*(μ/scale n) = (s.card:ℝ)/scale n := by
    rw [← mul_div_assoc]
    exact congrArg (fun a : ℝ => a/scale n) (mul_div_cancel₀ _ (by positivity))
  obtain ⟨hl,hu⟩ := bounds h i
  apply abs_le.mpr
  unfold μ at he hμ hr
  constructor <;> linarith

#print axioms total
#print axioms bounds
#print axioms deviation
end Dasef.Safe
