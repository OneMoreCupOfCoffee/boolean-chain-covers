import PartitionIndex

/-! Upper bounds before specializing the number of buckets. -/
noncomputable section
namespace Dasef.Partition
open Finset
open scoped Classical

variable {r K B : ℕ}

def price (B K : ℕ) (p : Setoid (Fin r)) : ℝ :=
  (B.descFactorial (degree p) : ℝ) * (K:ℝ)^(r-degree p) / (B:ℝ)^r

theorem power (hB : 0 < B) (K : ℕ) (p : Setoid (Fin r)) :
    price B K p ≤ ((K:ℝ)/B)^(r-degree p) := by
  have h : (B.descFactorial (degree p):ℝ) ≤ (B:ℝ)^degree p := by
    exact_mod_cast Nat.descFactorial_le_pow B (degree p)
  have he : (B:ℝ)^r = (B:ℝ)^degree p * (B:ℝ)^(r-degree p) := by
    rw [← pow_add,Nat.add_sub_of_le (degree_le p)]
  unfold price
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity : (0:ℝ) ≤ (B:ℝ)^r)).trans_eq ?_
  rw [he, div_pow, mul_div_mul_left _ _ (by positivity : (B:ℝ)^degree p ≠ 0)]

theorem other (hB : 0 < B) (hk : K ≤ B) {p : Setoid (Fin r)} (hp : p ≠ ⊥) :
    price B K p ≤ (K:ℝ)/B := by
  have h1 : (K:ℝ)/B ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have hd : 1 ≤ r-degree p := by have := fewer hp; omega
  exact (power hB K p).trans ((pow_le_pow_of_le_one (by positivity) h1 hd).trans_eq (pow_one _))

theorem upper (r : ℕ) (hB : 0 < B) (hk : K ≤ B) :
    (∑ p : Setoid (Fin r), price B K p) ≤
      1 + (Fintype.card (Setoid (Fin r)):ℝ) * ((K:ℝ)/B) := by
  let s := (univ : Finset (Setoid (Fin r))).erase ⊥
  rw [← add_sum_erase _ _ (mem_univ (⊥ : Setoid (Fin r)))]
  apply add_le_add
  · have h := power hB K (⊥ : Setoid (Fin r))
    rw [(degree_eq _).mpr rfl,Nat.sub_self,pow_zero] at h
    exact h
  · have hc : s.card ≤ Fintype.card (Setoid (Fin r)) := card_le_univ _
    calc
      _ ≤ ∑ _p ∈ s, (K:ℝ)/B := sum_le_sum fun _ hp => other hB hk (mem_erase.mp hp).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

#print axioms power
#print axioms other
#print axioms upper
end Dasef.Partition
