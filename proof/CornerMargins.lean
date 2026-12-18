import FibrePhysical
import CornerScale

/-! Uniform bounds for all corner margins under the exact rounded ranks. -/
noncomputable section
namespace Dasef.Corner
open Finset Words Fibre
variable {r K n : ℕ} {T v : ℝ}

/-- The range includes both ends of every band and the lower corner. -/
theorem within {x : ℝ} (hK : 0 < K) (ht : 0 ≤ T) (hv : 1 ≤ v)
    (i : Fin K) (a : ℕ) (ha : a ≤ ⌊2*T*v/K⌋₊) (hbase : 0 ≤ x-T*v) :
    |((⌊x-T*v⌋₊ + i.val * ⌊2*T*v/K⌋₊ + a : ℕ) : ℝ) - x| ≤ (T+1)*v := by
  have hp : 0 < v := by linarith
  have hi : (i.val+1)*⌊2*T*v/K⌋₊ ≤ K * ⌊2*T*v/K⌋₊ :=
    Nat.mul_le_mul_right _ i.isLt
  have hh : ((i.val * ⌊2*T*v/K⌋₊ + a : ℕ) : ℝ) ≤ 2*T*v := by
    have hf' := (le_div_iff₀ (show 0 < (K:ℝ) by positivity)).mp
      (Nat.floor_le (show 0 ≤ 2*T*v/K by positivity))
    rw [mul_comm] at hf'
    rw [Nat.add_mul,one_mul] at hi
    refine le_trans (Nat.cast_le.mpr (le_trans (Nat.add_le_add_left ha _) hi)) ?_
    rw [Nat.cast_mul]
    exact hf'
  rw [Nat.add_assoc, Nat.cast_add]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [Nat.lt_floor_add_one (x-T*v),
      Nat.cast_nonneg (α := ℝ) (i.val * ⌊2*T*v/K⌋₊ + a)]
  · linarith [Nat.floor_le hbase]

theorem margins (m : Letter r → ℕ) (hm : ∑ c, m c = n)
    (hK : 0 < K) (ht : 0 ≤ T) (hv : 1 ≤ v)
    (i : Fin r → Fin K) (a : Fin r → ℕ) (ha : ∀ j, a j ≤ ⌊2*T*v/K⌋₊)
    (hx : T*v ≤ (n:ℝ)/(r+1))
    (h : ∀ j, initial m j =
        ⌊((j.val+1:ℝ) * ((n:ℝ)/(r+1))) - T*v⌋₊ + (i j).val * ⌊2*T*v/K⌋₊ + a j) :
    ∀ c, |(m c : ℝ) - (n:ℝ)/(r+1)| ≤ 2*(T+1)*v := by
  let μ := (n:ℝ)/(r+1)
  have hm' : 0 ≤ μ := by unfold μ; positivity
  have hp : 0 ≤ (T+1)*v := mul_nonneg (by positivity) (by linarith)
  have hg (b : ℕ) (hb : b ≤ r+1) :
      |(cumulative m b : ℝ) - b*μ| ≤ (T+1)*v := by
    cases b with
    | zero => simpa [cumulative] using hp
    | succ j =>
      by_cases hj : j < r
      · let z : Fin r := ⟨j,hj⟩
        have he : cumulative m (j+1) = initial m z := by
          simp only [initial,cut,cumulative,z,Nat.lt_succ_iff]
        rw [he,h z, Nat.cast_succ]
        exact within hK ht hv (i z) (a z) (ha z) (by
          change 0 ≤ ((j:ℝ)+1)*μ - T*v
          change T*v ≤ μ at hx
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hm'])
      · have he : j = r := by omega
        subst j
        have hh : cumulative m (r+1) = n := by
          rw [cumulative, filter_true_of_mem (fun c _ => c.isLt), hm]
        have hμ : ((r:ℝ)+1)*μ = n := by unfold μ; field_simp
        rw [hh,Nat.cast_succ,hμ,sub_self,abs_zero]; exact hp
  intro c
  have h1 := abs_le.mp (hg c.val c.isLt.le)
  have h2 := abs_le.mp (hg (c.val+1) c.isLt)
  rw [cumulative_step, Nat.cast_add, Nat.cast_succ] at h2
  rw [abs_le]
  change -(2*(T+1)*v) ≤ (m c:ℝ) - μ ∧ (m c:ℝ) - μ ≤ 2*(T+1)*v
  constructor <;> linarith

#print axioms within
#print axioms margins
end Dasef.Corner
