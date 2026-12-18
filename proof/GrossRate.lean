import DriftReserve
import SeedDecay

/-! A single small probability pays for all lower count tests, including
comparison with the largest layer. -/
noncomputable section
namespace Dasef.Gross
open Filter Topology Real Drift SeedDecay

variable {n : ℕ}

theorem rate {q : ℝ} (hq : 0 < q) {s : ℕ} (hx : 0 < scale n)
    (hs : scale n ^ 3 ≤ (s:ℝ)) :
    exp (-(s:ℝ)*(1/scale n)^2/(4*q)) ≤ envelope q n := by
  rw [envelope, exp_le_exp, neg_mul, neg_div, neg_mul, neg_le_neg_iff]
  change 1/(4*q)*scale n ≤ _
  calc
    _ = scale n ^ 3 * (1/scale n)^2 / (4*q) := by field_simp
    _ ≤ _ := by gcongr

def cost (r n : ℕ) : ℝ :=
  (n:ℝ)*((r:ℝ)+1)*(((n:ℝ)+1)^(r+1)) * envelope ((r:ℝ)+1) n

theorem decay (r : ℕ) : Tendsto (cost r) atTop (𝓝 0) := by
  have hh := (envelope_limit (C := (r:ℝ)+1) (by positivity)
    ((r+1+1:ℕ):ℝ)).const_mul (((r:ℝ)+1)*2^(r+1))
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards with n
    unfold cost envelope
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 ≤ envelope ((r:ℝ)+1) n := (Real.exp_pos _).le
  rw [cost, Real.rpow_natCast, pow_succ (n:ℝ) (r+1)]
  calc
    _ ≤ (n:ℝ)*((r:ℝ)+1)*((2*n:ℝ)^(r+1)) * envelope ((r:ℝ)+1) n := by
      have h : (n:ℝ)+1 ≤ 2*n := by linarith
      gcongr
    _ = _ := by rw [mul_pow]; ring

#print axioms rate
#print axioms decay
end Dasef.Gross
