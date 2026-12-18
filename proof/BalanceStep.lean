import LayerCeiling

/-! Comparing the multinomial coefficients obtained by adding one letter
at different coordinates of the same smaller composition. -/
noncomputable section
namespace Dasef.Balance
open Finset Words

variable {r n : ℕ} (m : Letter r → ℕ)

def addAt (i k : Letter r) := m k + if k = i then 1 else 0

theorem add_sum (i : Letter r) : ∑ k, addAt m i k = (∑ k, m k) + 1 := by
  simp [addAt,sum_add_distrib]

theorem add_product (i : Letter r) :
    (∏ k, (addAt m i k).factorial) = (m i + 1) * ∏ k, (m k).factorial := by
  have h : (∏ k ∈ univ.erase i, (addAt m i k).factorial) =
      ∏ k ∈ univ.erase i, (m k).factorial := by
    refine prod_congr rfl fun k hk => ?_
    simp [addAt,(mem_erase.mp hk).1]
  rw [← mul_prod_erase _ (fun k => (addAt m i k).factorial) (mem_univ i),
    ← mul_prod_erase _ (fun k => (m k).factorial) (mem_univ i),h,
    show addAt m i i = m i + 1 by simp [addAt],Nat.factorial_succ,mul_assoc]

theorem exchange (i j : Letter r) :
    (m i + 1) * Nat.multinomial univ (addAt m i) =
    (m j + 1) * Nat.multinomial univ (addAt m j) := by
  have h (a : Letter r) : (∏ k, (m k).factorial) *
      ((m a + 1) * Nat.multinomial univ (addAt m a)) = ((∑ k, m k) + 1).factorial := by
    rw [← mul_assoc,mul_comm _ (m a+1),← add_product,Nat.multinomial_spec,add_sum]
  exact Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos univ m) ((h i).trans (h j).symm)

/-- Moving a unit from a part at least two larger gives a strict improvement. -/
theorem improve (i j : Letter r) (h : m j + 1 < m i) :
    ∃ u : Letter r → ℕ, (∑ k, u k = ∑ k, m k) ∧
      Nat.multinomial univ m < Nat.multinomial univ u := by
  let a := fun k => m k - if k = i then 1 else 0
  have h₁ : a i + 1 = m i := by
    simp only [a,ite_true]
    omega
  have hne : j ≠ i := by rintro rfl; omega
  have h₂ : a j = m j := by simp [a,hne]
  have he : addAt a i = m := by
    funext k
    by_cases hk : k = i
    · subst k
      simpa only [addAt,ite_true] using h₁
    · simp [addAt,a,hk]
  have heq := exchange a i j
  rw [he,h₁,h₂] at heq
  refine ⟨addAt a j,?_,?_⟩
  · exact (add_sum a j).trans ((add_sum a i).symm.trans (congrArg (fun u => ∑ k, u k) he))
  · by_contra! hn
    have hl := heq.le.trans (Nat.mul_le_mul_left _ hn)
    exact (Nat.mul_lt_mul_of_pos_right h (Nat.multinomial_pos univ m)).not_ge hl

theorem necessary (htot : ∑ c, m c = n)
    (hmax : ∀ a : Letter r → ℕ, (∑ c, a c = n) →
      (Nat.multinomial univ a : ℝ) ≤ Nat.multinomial univ m) :
    ∀ i j, m i ≤ m j + 1 := by
  intro i j
  by_contra! h
  obtain ⟨u,hu,hgt⟩ := improve m i j h
  exact hgt.not_ge (by exact_mod_cast hmax u (hu.trans htot))

#print axioms add_sum
#print axioms add_product
#print axioms exchange
#print axioms improve
#print axioms necessary
end Dasef.Balance
