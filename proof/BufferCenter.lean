import BufferSize
import Typical
import WordSites

/-! Uniform centers for the sampled table after translating the margins. -/
noncomputable section
namespace Dasef.Buffer
open Corner Finset Words Geometry
variable {r B n : ℕ} {I : Type} [Fintype I]

def main (r B n : ℕ) := (n:ℝ) / (r*(B:ℝ)*((r:ℝ)+1))
def special (r B n : ℕ) (_ : Letter r) : ℝ := extra r B n / ((r:ℝ)+1)
def lower (r B : ℕ) : ℝ := 1 / (2 * (r:ℝ)*B*((r:ℝ)+1))

def radius (n : ℕ) : Index I (Letter r) (Letter r) → ℝ :=
  Sum.elim (fun _ => x n^19) (Sum.elim (fun _ => x n^14) (fun _ => x n^19))

theorem lower_pos (hr : 0 < r) (hb : 0 < B) : 0 < lower r B := by
  unfold lower
  positivity

theorem main_eq (hr : 0 < r) (hb : 0 < B) (n : ℕ) :
    main r B n = 2 * (lower r B * x n^20) := by
  rw [twenty]
  unfold main lower
  field_simp

theorem margin_eq (hr : 0 < r) (hb : 0 < B) (hi : Fintype.card I = r*B) :
    (Fintype.card I:ℝ) * main r B n = n/((r:ℝ)+1) := by
  rw [hi,Nat.cast_mul,main]
  field_simp

theorem reference (hr : 0 < r) (hb : 0 < B) (hi : Fintype.card I = r*B)
    (hlo : x n^18/2 ≤ (extra r B n : ℝ)) (hx : 1 ≤ x n)
    (j : Index I (Letter r) (Letter r)) :
    let μ := mean (main r B n) (special r B n) j
    (lower r B*x n^20 ≤ μ ∧ radius n j = x n^19) ∨
    (lower r B*x n^18 ≤ μ ∧ radius n j = x n^14) := by
  have hx0 : 0 < x n := by linarith
  have hp : 0 ≤ lower r B := (lower_pos hr hb).le
  have h1 : lower r B*x n^20 ≤ main r B n := by
    rw [main_eq hr hb]
    linarith [mul_nonneg hp (show 0 ≤ x n ^ 20 by positivity)]
  have hI : (1:ℝ) ≤ Fintype.card I := by rw [hi]; exact_mod_cast (show 1 ≤ r*B from Nat.mul_pos hr hb)
  rcases j with _ | j | _
  · exact .inl ⟨h1,rfl⟩
  · refine Or.inr ⟨?_,rfl⟩
    change lower r B*x n^18 ≤ special r B n j
    rw [lower,special,div_mul_eq_mul_div,one_mul]
    have hs : (1:ℝ) ≤ r*(B:ℝ) := by simpa only [hi,Nat.cast_mul] using hI
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hf := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (extra r B n)) hs)
      (show 0 ≤ (r:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ (r:ℝ)+1 by positivity)]
  · exact .inl ⟨h1.trans (le_mul_of_one_le_left
      (by unfold main; positivity) hI),rfl⟩

theorem center_bound (hi : Fintype.card I = r*B) (hn : 0 < n)
    (m : Letter r → ℕ) (b : Option I) (j : Letter r) :
    |Concentration.center (rows r B n) m b j -
      (rows r B n b : ℝ)/((r:ℝ)+1)| ≤ |(m j:ℝ)-n/((r:ℝ)+1)| := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have htot := sum_rows (n := n) hi
  have hs : rows r B n b ≤ n :=
    (single_le_sum (f := rows r B n) (fun i _ => Nat.zero_le _) (mem_univ b)).trans_eq htot
  have hs' : (rows r B n b : ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hs)
  have h : Concentration.center (rows r B n) m b j -
      (rows r B n b : ℝ)/((r:ℝ)+1) =
      ((rows r B n b : ℝ)/n) * ((m j:ℝ)-n/((r:ℝ)+1)) := by
    rw [Concentration.center,htot]
    field_simp
  rw [h,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (rows r B n b:ℝ)/n)]
  exact mul_le_of_le_one_left (abs_nonneg _) hs'

theorem correction (hr : 0 < r) (hb : 0 < B)
    (hhi : (extra r B n:ℝ) ≤ ((r:ℝ)+1)*x n^18) :
    |(blockSize r B n : ℝ)/((r:ℝ)+1) - main r B n| ≤ x n^18 := by
  have he : (extra r B n : ℝ) + r*(B:ℝ)*blockSize r B n = n := by
    exact_mod_cast full r B n
  have heq : (blockSize r B n : ℝ)/((r:ℝ)+1) - main r B n =
      -((extra r B n : ℝ)/(r*(B:ℝ)*((r:ℝ)+1))) := by
    unfold main
    field_simp
    linarith
  rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h : (1:ℝ) ≤ r*(B:ℝ) := by exact_mod_cast (show 1 ≤ r*B from Nat.mul_pos hr hb)
  linarith [le_mul_of_one_le_left
    (show 0 ≤ ((r:ℝ)+1)*x n^18 by positivity) h]

#print axioms lower_pos
#print axioms main_eq
#print axioms margin_eq
#print axioms reference
#print axioms center_bound
#print axioms correction
end Dasef.Buffer
