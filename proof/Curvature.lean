import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed mixed differences of log-factorials

All factorial arguments inside the rectangle are nonnegative. The unit
logarithmic increments required below are strictly inside that interval.
-/

noncomputable section
namespace Dasef.Curvature

open Real Finset

def logFac (z : ℤ) : ℝ := Real.log (z.toNat.factorial : ℝ)

/-- Uniform first-difference errors telescope over a signed interval. -/
theorem telescope (f : ℤ → ℝ) (a : ℤ) {L ε : ℝ}
    (h : ∀ j : ℤ, min 0 a ≤ j → j < max 0 a → |f (j + 1) - f j - L| ≤ ε) :
    |f a - f 0 - (a : ℝ) * L| ≤ |(a : ℝ)| * ε := by
  induction a using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k hk ih =>
    have ih' := ih fun j hj hj' => h j (by omega) (by omega)
    have he := h k (by omega) (by omega)
    have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Int.cast_add, Int.cast_one]
    calc
      _ = |(f k - f 0 - (k : ℝ) * L) + (f (k + 1) - f k - L)| := by
        congr 1
        ring
      _ ≤ |(k : ℝ)| * ε + ε := (abs_add_le _ _).trans (add_le_add ih' he)
      _ = _ := by rw [abs_of_nonneg hk', abs_of_nonneg (by positivity)]; ring
  | pred k hk ih =>
    have ih' := ih fun j hj hj' => h j (by omega) (by omega)
    have he := h (k - 1) (by omega) (by omega)
    rw [sub_add_cancel] at he
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [Int.cast_sub, Int.cast_one]
    calc
      _ = |(f k - f 0 - (k : ℝ) * L) + -(f k - f (k - 1) - L)| := by
        congr 1
        ring
      _ ≤ |(k : ℝ)| * ε + ε :=
        (abs_add_le _ _).trans (add_le_add ih' (by rw [abs_neg]; exact he))
      _ = _ := by rw [abs_of_nonpos hk', abs_of_nonpos (by linarith)]; ring

/-- A forward difference of log-factorials is a logarithm. -/
theorem logFac_step (z : ℤ) (hz : 0 ≤ z) :
    logFac (z + 1) - logFac z = Real.log ((z : ℝ) + 1) := by
  lift z to ℕ using hz
  unfold logFac
  rw [show ((z : ℤ) + 1).toNat = z + 1 by omega, Int.toNat_natCast, Nat.factorial_succ]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), add_sub_cancel_right]

/-- Signed rectangle estimate from a bound on the unit log increments. -/
theorem mixed (N a b : ℤ) {L ε : ℝ} (hN : 0 ≤ N + min 0 a + min 0 b)
    (h : ∀ k : ℤ, N + min 0 a + min 0 b < k → k < N + max 0 a + max 0 b →
      |Real.log ((k : ℝ) + 1) - Real.log k - L| ≤ ε) :
    |logFac (N + a + b) - logFac (N + a) - logFac (N + b) + logFac N -
      (a : ℝ) * b * L| ≤ |(a : ℝ) * b| * ε := by
  let g (i : ℤ) := logFac (N + i + b) - logFac (N + i)
  have hg (i : ℤ) (hi : min 0 a ≤ i) (hi' : i < max 0 a) :
      |g (i + 1) - g i - (b : ℝ) * L| ≤ |(b : ℝ)| * ε := by
    let d (j : ℤ) := logFac (N + i + j + 1) - logFac (N + i + j)
    have he : g (i + 1) - g i = d b - d 0 := by
      dsimp [g, d]
      rw [show N + (i + 1) + b = N + i + b + 1 by omega,
          show N + (i + 1) = N + i + 1 by omega, add_zero]
      ring
    rw [he]
    apply telescope
    intro j hj hj'
    dsimp [d]
    rw [logFac_step _ (by omega), logFac_step _ (by omega)]
    simpa only [Int.cast_add, Int.cast_one, add_assoc] using
      h (N + i + j + 1) (by omega) (by omega)
  have ha := telescope g a hg
  dsimp [g] at ha
  rw [add_zero, sub_sub_eq_add_sub, ← mul_assoc] at ha
  rw [abs_mul, mul_assoc |(a : ℝ)|]
  convert ha using 2
  ring

/-- Exact reciprocal bounds on one logarithmic increment. -/
theorem unit_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : 0 < x + 1 := by positivity
  rw [← Real.log_div hx1.ne' hx.ne']
  constructor
  · calc
      _ = 1 - ((x + 1) / x)⁻¹ := by rw [inv_div]; field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx)
  · calc
      _ ≤ (x + 1) / x - 1 := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
      _ = _ := by field_simp; ring

/-- Bounds at the two ends of a containing interval suffice. -/
theorem window (N a b lo hi : ℤ) {L ε : ℝ} (hlo : 0 ≤ lo)
    (hl : lo ≤ N + min 0 a + min 0 b) (hu : N + max 0 a + max 0 b ≤ hi)
    (hL : L - ε ≤ 1 / (hi : ℝ)) (hU : 1 / ((lo : ℝ) + 1) ≤ L + ε) :
    |logFac (N + a + b) - logFac (N + a) - logFac (N + b) + logFac N -
      (a : ℝ) * b * L| ≤ |(a : ℝ) * b| * ε := by
  refine mixed N a b (hlo.trans hl) ?_
  intro k hk hk'
  have h0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hkl : (lo : ℝ) + 1 ≤ k := by exact_mod_cast (show lo + 1 ≤ k by omega)
  have hku : (k : ℝ) + 1 ≤ hi := by exact_mod_cast (show k + 1 ≤ hi by omega)
  have l := (hL.trans (one_div_le_one_div_of_le (by positivity) hku)).trans (unit_log h0).1
  have u := (unit_log h0).2.trans ((one_div_le_one_div_of_le (by positivity) hkl).trans hU)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On a rectangle contained in a radius-`ρ` window about `μ`, a single
reciprocal approximates each unit logarithmic increment. -/
theorem radius (N a b : ℤ) {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 ≤ ρ) (hr : 2 * ρ ≤ μ)
    (hl : μ - ρ ≤ ((N + min 0 a + min 0 b : ℤ) : ℝ))
    (hu : ((N + max 0 a + max 0 b : ℤ) : ℝ) ≤ μ + ρ) :
    |logFac (N + a + b) - logFac (N + a) - logFac (N + b) + logFac N -
      (a : ℝ) * b * (1 / μ)| ≤ |(a : ℝ) * b| * (2 * ρ / μ ^ 2) := by
  have hpos : 0 < μ - ρ := by linarith
  have hlo : 0 < N + min 0 a + min 0 b := by exact_mod_cast hpos.trans_le hl
  have hhi : (0 : ℝ) < ((N + max 0 a + max 0 b : ℤ) : ℝ) := by
    exact_mod_cast (show 0 < N + max 0 a + max 0 b by omega)
  refine window N a b _ _ hlo.le le_rfl le_rfl ?_ ?_
  · apply le_trans _ (one_div_le_one_div_of_le hhi hu)
    field_simp
    nlinarith [mul_nonneg hμ.le hρ]
  · have le : μ - ρ ≤ ((N + min 0 a + min 0 b : ℤ) : ℝ) + 1 := by linarith
    apply (one_div_le_one_div_of_le hpos le).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hr hρ]

variable {β ι : Type*} [Fintype β]

/-- Signed log-factorial potential, including a free normalizing constant. -/
def potential (C : ℝ) (s : β → ℝ) (x : β → ℤ) : ℝ :=
  C + ∑ j, s j * logFac (x j)

def leading (s μ : β → ℝ) (a b : β → ℤ) : ℝ :=
  ∑ j, s j * (a j : ℝ) * b j / μ j

def budget (μ ρ : β → ℝ) (a b : β → ℤ) : ℝ :=
  ∑ j, 2 * |(a j : ℝ) * b j| * ρ j / (μ j) ^ 2

/-- The mixed difference in the same order as two successive changes of
negative log mass. Signed coefficients can be anywhere in `[-1,1]`. -/
theorem potential_bound (C : ℝ) (s μ ρ : β → ℝ) (x a b : β → ℤ)
    (hs : ∀ j, |s j| ≤ 1) (hμ : ∀ j, 0 < μ j) (hρ : ∀ j, 0 ≤ ρ j)
    (hr : ∀ j, 2 * ρ j ≤ μ j)
    (hl : ∀ j, μ j - ρ j ≤ ((x j + min 0 (a j) + min 0 (b j) : ℤ) : ℝ))
    (hu : ∀ j, ((x j + max 0 (a j) + max 0 (b j) : ℤ) : ℝ) ≤ μ j + ρ j) :
    |(potential C s (x + b + a) - potential C s (x + b)) -
      (potential C s (x + a) - potential C s x) - leading s μ a b| ≤ budget μ ρ a b := by
  simp only [potential, leading, budget, add_sub_add_left_eq_sub, ← sum_sub_distrib, Pi.add_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  have hj := radius (x j) (a j) (b j) (hμ j) (hρ j) (hr j) (hl j) (hu j)
  calc
    _ = |s j * (logFac (x j + a j + b j) - logFac (x j + a j) -
        logFac (x j + b j) + logFac (x j) - (a j : ℝ) * b j * (1 / μ j))| := by
      rw [add_right_comm (x j) (b j) (a j)]
      congr 1
      ring
    _ ≤ 1 * (|(a j : ℝ) * b j| * (2 * ρ j / (μ j) ^ 2)) := by
      rw [abs_mul]
      exact mul_le_mul (hs j) hj (abs_nonneg _) zero_le_one
    _ = _ := by ring

/-- The same budget works after any `t` or fewer shifts if the original
window has room for those shifts and the two sides of the rectangle. -/
theorem shifted (C : ℝ) (s μ ρ : β → ℝ) (x a b : β → ℤ) (d : ι → β → ℤ) (U : Finset ι)
    {t : ℕ} {M : ℝ} (hs : ∀ j, |s j| ≤ 1) (hμ : ∀ j, 0 < μ j) (hρ : ∀ j, 0 ≤ ρ j)
    (hr : ∀ j, 2 * ρ j ≤ μ j) (hM : 0 ≤ M) (ht : U.card ≤ t)
    (hx : ∀ j, |(x j : ℝ) - μ j| ≤ ρ j - ((t : ℝ) + 2) * M)
    (ha : ∀ j, |(a j : ℝ)| ≤ M) (hb : ∀ j, |(b j : ℝ)| ≤ M)
    (hd : ∀ k ∈ U, ∀ j, |(d k j : ℝ)| ≤ M) :
    |(potential C s ((x + ∑ k ∈ U, d k) + b + a) - potential C s ((x + ∑ k ∈ U, d k) + b)) -
      (potential C s ((x + ∑ k ∈ U, d k) + a) - potential C s (x + ∑ k ∈ U, d k)) -
      leading s μ a b| ≤ budget μ ρ a b := by
  have hsum (j : β) : |(((∑ k ∈ U, d k) j : ℤ) : ℝ)| ≤ (t : ℝ) * M := by
    rw [Finset.sum_apply, Int.cast_sum]
    calc
      _ ≤ ∑ _k ∈ U, M := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => hd k hk j)
      _ = (U.card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hM
  have low (z : ℤ) (hz : |(z : ℝ)| ≤ M) : -M ≤ ((min 0 z : ℤ) : ℝ) := by
    rcases min_choice 0 z with h | h
    · rw [h, Int.cast_zero]; exact neg_nonpos.mpr hM
    · rw [h]; exact (abs_le.mp hz).1
  have up (z : ℤ) (hz : |(z : ℝ)| ≤ M) : ((max 0 z : ℤ) : ℝ) ≤ M := by
    rcases max_choice 0 z with h | h
    · rw [h, Int.cast_zero]; exact hM
    · rw [h]; exact (abs_le.mp hz).2
  apply potential_bound C s μ ρ _ a b hs hμ hρ hr
  · intro j
    simp only [Int.cast_add, Pi.add_apply]
    linarith only [(abs_le.mp (hx j)).1, (abs_le.mp (hsum j)).1, low _ (ha j), low _ (hb j)]
  · intro j
    simp only [Int.cast_add, Pi.add_apply]
    linarith only [(abs_le.mp (hx j)).2, (abs_le.mp (hsum j)).2, up _ (ha j), up _ (hb j)]

#print axioms telescope
#print axioms logFac_step
#print axioms mixed
#print axioms unit_log
#print axioms window
#print axioms radius
#print axioms potential_bound
#print axioms shifted

end Dasef.Curvature
