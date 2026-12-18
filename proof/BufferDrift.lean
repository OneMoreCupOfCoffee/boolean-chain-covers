import BufferSize
import CornerReady

/-! Simultaneous margin bounds over all cells and translated margins up
to the fixed even moment degree. -/
noncomputable section
namespace Dasef.Buffer
open Filter Finset Words Corner Real

def jump (r : ℕ) (T : ℝ) := 2*(r:ℝ)*T
def drift (r d : ℕ) (T : ℝ) := 2*(T+1)+(d:ℝ)*jump r T

def ranksAt (T : ℝ) {r K : ℕ} (n : ℕ) (t : Fin r → Fin K)
    (m : Letter r → ℕ) : Prop := ∀ j, Fibre.initial m j =
    ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ + (t j).val * length T K n

structure Wide (r n d : ℕ) (T : ℝ) : Prop where
  one : 1 ≤ x n
  high : drift r d T * ((r:ℝ)+1) ≤ √(n:ℝ)

variable {r K n d : ℕ} {T : ℝ}

theorem wide (r d : ℕ) (T : ℝ) : ∀ᶠ n : ℕ in atTop, Wide r n d T := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [x_limit.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (drift r d T * ((r:ℝ)+1)))]
    with n hx hn using ⟨hx,hn⟩

theorem drift_nonneg (r d : ℕ) (ht : 0 ≤ T) : 0 ≤ drift r d T := by
  unfold drift jump; positivity

theorem high_margin (h : Wide r n d T) :
    drift r d T * √(n:ℝ) ≤ (n:ℝ)/((r:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)+1)]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h.high (sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg n))

variable (t : Fin r → Fin K) (m : Letter r → ℕ)
    (u : Letter r → ℤ) (h : Wide r n d T)
    (hk : 0 < K) (ht : 0 ≤ T) (hm : ∑ c, m c = n) (hr : ranksAt T n t m)
    (hu : ∀ i, |(u i : ℝ)| ≤ jump r T * √(n:ℝ))

include h hk ht hm hr hu in
theorem translated (k : ℕ) (hkd : k ≤ d) (i : Letter r) :
    |(((m i : ℤ) + k * u i : ℤ) : ℝ) - (n:ℝ)/((r:ℝ)+1)| ≤ drift r d T * √(n:ℝ) := by
  have hj : 0 ≤ jump r T := by unfold jump; positivity
  have ht' : T ≤ drift r d T := by
    unfold drift
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hj]
  have hv : 1 ≤ √(n:ℝ) := by rw [← ten]; exact one_le_pow₀ h.one
  have hb := margins m hm hk ht hv t (fun _ => 0) (fun _ => Nat.zero_le _)
    ((mul_le_mul_of_nonneg_right ht' (sqrt_nonneg _)).trans (high_margin h))
    (by intro j; rw [Nat.add_zero]; exact hr j) i
  push_cast
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
  have hh : (k:ℝ)*|(u i:ℝ)| ≤ d*(jump r T*√(n:ℝ)) :=
    mul_le_mul (by exact_mod_cast hkd) (hu i) (abs_nonneg _) (Nat.cast_nonneg _)
  unfold drift
  linarith

include h hk ht hm hr hu in
theorem positive (k : ℕ) (hkd : k ≤ d) (i : Letter r) :
    0 ≤ (m i : ℤ) + k * u i := by
  have hl := (abs_le.mp (translated t m u h hk ht hm hr hu k hkd i)).1
  have he : (0:ℝ) ≤ (((m i : ℤ) + k * u i : ℤ) : ℝ) := by linarith [high_margin h]
  exact_mod_cast he

#print axioms wide
#print axioms drift_nonneg
#print axioms high_margin
#print axioms translated
#print axioms positive
end Dasef.Buffer
