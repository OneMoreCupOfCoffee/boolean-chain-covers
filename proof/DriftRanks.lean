import MixDisplacement
import FibrePhysical

/-! Full-layer margin identity. Reversing the h−1 main moves leaves
one forward unit at each previous boundary, including repeated cuts. -/
noncomputable section
namespace Dasef.Drift
open Finset Words Fibre
variable {r K : ℕ}

theorem prefix_delta (w : ℕ) (i j : Fin r) :
    (∑ c ∈ cut (some j), Mix.delta w i c) = if i = j then -(w : ℤ) else 0 := by
  have hs (z : Letter r) :
      (∑ c ∈ cut (some j), if c = z then (w : ℤ) else 0) =
        if z.val ≤ j.val then (w : ℤ) else 0 := by
    by_cases h : z.val ≤ j.val
    · have hm : z ∈ cut (some j) := by simp [cut,h]
      rw [sum_eq_single_of_mem z hm (fun b _ hb => ite_eq_right hb)]
      simp [h]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun c hc => ?_
      have hn : c ≠ z := by
        intro he
        subst c
        exact h (mem_filter.mp hc).2
      rw [ite_eq_right hn]
  unfold Mix.delta
  rw [sum_sub_distrib, hs (right i), hs (left i)]
  simp only [left, right, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

theorem prefix_total (t : Fin r → Fin K) (w : ℕ) (j : Fin r) :
    (∑ c ∈ cut (some j), Mix.total t w c) = -((t j).val : ℤ) * w := by
  simp only [Mix.total, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  rw [sum_comm]
  simp [← mul_sum, prefix_delta, mul_ite]

private theorem total_zero (t : Fin r → Fin K) (w : ℕ) :
    (∑ c, Mix.total t w c) = 0 := by
  simp only [Mix.total, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum, Mix.delta_sum, mul_zero, sum_const_zero]

private theorem zero_of_prefix (x : Letter r → ℤ) (hall : ∑ c, x c = 0)
    (hcut : ∀ j, (∑ c ∈ cut (some j), x c) = 0) (i : Letter r) : x i = 0 := by
  have pp (a : ℕ) : (∑ c ∈ univ.filter (fun c : Letter r => c.val < a), x c) = 0 := by
    cases a with
    | zero => simp
    | succ j =>
      by_cases h : j < r
      · simpa only [cut, Nat.lt_succ_iff] using hcut ⟨j,h⟩
      · rw [filter_true_of_mem (fun c _ => by omega), hall]
  have he : (univ.filter fun c : Letter r => c.val < i.val + 1) =
      insert i (univ.filter fun c : Letter r => c.val < i.val) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hp := pp (i.val+1)
  rw [he, sum_insert (by simp), pp, add_zero] at hp
  exact hp

theorem drift (t : Fin r → Fin K) (m start : Letter r → ℕ) (h : ℕ)
    (hh : 1 ≤ h) (htot : ∑ c, m c = ∑ c, start c)
    (hr : ∀ j, initial m j = initial start j + (t j).val * h) (c : Letter r) :
    (m c : ℤ) + Mix.total t (h-1) c = (start c : ℤ) - Mix.total t 1 c := by
  let x := fun j => (m j : ℤ) + Mix.total t (h-1) j + Mix.total t 1 j - (start j : ℤ)
  have hall : ∑ j, x j = 0 := by
    simp only [x, sum_sub_distrib, sum_add_distrib, total_zero, add_zero,
      ← Nat.cast_sum, htot, sub_self]
  have hc (j : Fin r) : (∑ a ∈ cut (some j), x a) = 0 := by
    simp only [x, sum_sub_distrib, sum_add_distrib, prefix_total, ← Nat.cast_sum]
    have he := hr j
    unfold initial at he
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_one]
    ring
  have hp := zero_of_prefix x hall hc c
  unfold x at hp
  omega

#print axioms prefix_delta
#print axioms prefix_total
#print axioms drift
end Dasef.Drift
