import Seeds
import CornerFrame

/-! A lower count test on any fixed row of an unrestricted uniform word. -/
noncomputable section
namespace Dasef.Sample
open Finset Words Corner Real

variable {r n : ℕ} (s : Finset (Fin n))

abbrev Outside := {k : Fin n // k ∉ s}

def labels : Fin s.card ≃ ↥s :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm

def sites : Fin s.card ⊕ Outside s ≃ Fin n :=
  (Equiv.sumCongr (labels s) (Equiv.refl (Outside s))).trans
    (Equiv.Set.sumCompl (↑s : Set (Fin n)))

def split (r : ℕ) : Word n r ≃ Word s.card r × (Outside s → Letter r) :=
  (Equiv.arrowCongr (sites s).symm (Equiv.refl (Letter r))).trans
    (Equiv.sumArrowEquivProdArrow (Fin s.card) (Outside s) (Letter r))

theorem outside_card : Fintype.card (Outside s) = n - s.card := by
  have h := Fintype.card_congr (sites s)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  omega

/-- Every assignment, including the empty one, has the same number of extensions. -/
theorem extensions (a : Word s.card r) :
    (univ.filter fun x : Word n r => (split s r x).1 = a).card = (r+1)^(n-s.card) := by
  have he : (univ : Finset (Outside s → Letter r)).card = (r+1)^(n-s.card) := by
    rw [card_univ,Fintype.card_fun,outside_card,Fintype.card_fin]
  rw [← he]
  refine card_bij (fun x _ => (split s r x).2) (fun _ _ => mem_univ _) ?_ ?_
  · intro x hx y hy h
    exact (split s r).injective (Prod.ext
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h)
  · intro b _
    exact ⟨(split s r).symm (a,b),by simp,by simp⟩

theorem total (F : Word s.card r → ℝ) :
    (∑ x : Word n r, F (split s r x).1) =
      (Fintype.card (Outside s → Letter r) : ℝ) * ∑ a, F a := by
  rw [Equiv.sum_comp (split s r) (fun p => F p.1), Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_sum]

def score (i c : Letter r) : ℝ := if c = i then (r:ℝ)+1 else 0

theorem observe (i : Letter r) (x : Word n r) :
    (∑ j, score i ((split s r x).1 j)) =
      ((s.filter fun k => x k = i).card:ℝ) * ((r:ℝ)+1) := by
  calc
    _ = ∑ k : s, score i (x k) := (labels s).sum_comp (fun k => score i (x k))
    _ = ∑ k ∈ s, score i (x k) :=
      (sum_subtype s (p := fun k => k ∈ s) (by simp) (fun k => score i (x k))).symm
    _ = _ := by
      unfold score
      rw [← sum_filter,sum_const,nsmul_eq_mul]

/-- Apply the finite lower-tail estimate to independent uniform letters. -/
theorem row (i : Letter r) {δ : ℝ} (hd : 0 ≤ δ) (d : ℕ) :
    (∑ a : Word d r, if (∑ j, score i (a j)) ≤ d*(1-δ) then (1:ℝ) else 0) ≤
      (Fintype.card (Word d r):ℝ) * exp (-(d:ℝ)*δ^2/(4*((r:ℝ)+1))) := by
  let p : Letter r → ℝ := fun _ => ((r:ℝ)+1)⁻¹
  have hq : 0 < (r:ℝ)+1 := by positivity
  have hn : ∑ c, p c = 1 := by
    simp [p,Letter,hq.ne']
  have hm : ∑ c, p c * score i c = 1 := by
    simp [p,score,mul_ite,hq.ne']
  have hx (c : Letter r) : score i c ∈ Set.Icc 0 ((r:ℝ)+1) := by
    unfold score
    split <;> simp [hq.le]
  have hm₁ (a : Word d r) : (Fintype.card (Word d r) : ℝ) * Seeds.mass p a = 1 := by
    simp only [Word,Letter,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one,Seeds.mass,p,prod_const,card_univ,← mul_pow,mul_inv_cancel₀ hq.ne',one_pow]
  have h := Seeds.lower p (score i) (by intro; unfold p; positivity) hn hm hq hd hx d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun a _ => by rw [mul_ite,hm₁,mul_zero])

/-- No rank layer is fixed here. The strict event on words lies in the
closed lower-tail event, including at a zero or integral cutoff. -/
theorem small (i : Letter r) {δ : ℝ} (hd : 0 ≤ δ) :
    ((univ.filter fun x : Word n r =>
      ((s.filter fun k => x k = i).card:ℝ) < (1-δ)*s.card / ((r:ℝ)+1)).card : ℝ) ≤
      (Fintype.card (Word n r):ℝ) * exp (-(s.card:ℝ)*δ^2/(4*((r:ℝ)+1))) := by
  let test := fun a : Word s.card r =>
    if (∑ j, score i (a j)) ≤ s.card*(1-δ) then (1:ℝ) else 0
  calc
    _ ≤ ∑ x : Word n r, test (split s r x).1 := by
      rw [← sum_boole]
      refine sum_le_sum fun x _ => ?_
      unfold test
      rw [observe, mul_comm (s.card:ℝ) (1-δ)]
      split_ifs with h hl
      · exact le_rfl
      · exact (hl ((lt_div_iff₀ (by positivity)).mp h).le).elim
      · exact zero_le_one
      · exact le_rfl
    _ ≤ _ := by
      rw [total, Fintype.card_congr (split s r), Fintype.card_prod, Nat.cast_mul,
        mul_comm (Fintype.card (Word s.card r):ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (row i hd s.card) (by positivity)

#print axioms outside_card
#print axioms extensions
#print axioms total
#print axioms observe
#print axioms row
#print axioms small
end Dasef.Sample
