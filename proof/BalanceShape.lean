import LayerCeiling

/-! A balanced composition has exactly the Euclidean remainder many larger
parts. This fixes its multinomial coefficient without choosing their order. -/
noncomputable section
namespace Dasef.Balance
open Finset Words

def coefficient (r n : ℕ) : ℕ :=
  let q := r+1
  let k := n/q
  let b := n%q
  n.factorial / ((k+1).factorial^b * k.factorial^(q-b))

variable {r n : ℕ} (m : Letter r → ℕ) (htot : ∑ c, m c = n)
    (hb : ∀ i j, m i ≤ m j + 1)

include htot hb in
theorem parts (i : Letter r) : m i = n/(r+1) ∨ m i = n/(r+1)+1 := by
  let k := n/(r+1)
  have hq : 0 < r+1 := by omega
  have hsum (a : ℕ) : (∑ _ : Letter r, a) = (r+1)*a := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have he : n%(r+1) + (r+1)*k = n := Nat.mod_add_div n (r+1)
  have hmod := Nat.mod_lt n hq
  have lo : k ≤ m i := by
    by_contra! ht
    have hh : ∑ c, m c < ∑ _ : Letter r, k := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,ht⟩
      have := hb j i
      omega
    rw [htot,hsum] at hh
    omega
  have hi : m i ≤ k+1 := by
    by_contra! ht
    have hh : (∑ _ : Letter r, (k+1)) ≤ ∑ c, m c := by
      refine sum_le_sum fun j _ => ?_
      have := hb i j
      omega
    rw [htot,hsum,Nat.mul_succ] at hh
    omega
  change m i = k ∨ m i = k+1
  omega

include htot hb in
theorem larger :
    (univ.filter fun i => m i = n/(r+1)+1).card = n%(r+1) := by
  let k := n/(r+1)
  have hs : ∑ i, m i = ∑ i, (k + if m i = k+1 then 1 else 0) := by
    refine sum_congr rfl fun i _ => ?_
    have h : m i = k ∨ m i = k+1 := parts m htot hb i
    split <;> omega
  rw [htot,sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_one] at hs
  have he : n%(r+1) + (r+1)*k = n := Nat.mod_add_div n (r+1)
  change (univ.filter fun i => m i = k+1).card = n%(r+1)
  omega

include htot hb in
theorem formula : Nat.multinomial univ m = coefficient r n := by
  let k := n/(r+1)
  let high := fun i => m i = k+1
  have hh : (univ.filter high).card = n%(r+1) := larger m htot hb
  have hl : (univ.filter fun i => ¬high i).card = r+1 - n%(r+1) := by
    have h := card_filter_add_card_filter_not (s := univ) high
    rw [hh,card_univ,Fintype.card_fin] at h
    omega
  have hp : (∏ i ∈ univ.filter high, (m i).factorial) =
      (k+1).factorial ^ (univ.filter high).card :=
    prod_eq_pow_card (fun i hi => congrArg Nat.factorial (show m i = k+1 from (mem_filter.mp hi).2))
  have hm : (∏ i ∈ univ.filter (fun i => ¬high i), (m i).factorial) =
      k.factorial ^ (univ.filter fun i => ¬high i).card := by
    apply prod_eq_pow_card
    intro i hi
    exact congrArg Nat.factorial ((parts m htot hb i).resolve_right (mem_filter.mp hi).2)
  rw [Nat.multinomial,htot,← prod_filter_mul_prod_filter_not univ high,hp,hm,hh,hl]
  rfl

#print axioms parts
#print axioms larger
#print axioms formula
end Dasef.Balance
