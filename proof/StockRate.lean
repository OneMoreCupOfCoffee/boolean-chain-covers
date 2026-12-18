import DriftReserve

/-! Deterministic inequalities for Appendix B, §2 at the actual tolerance. -/
noncomputable section
namespace Dasef.Stock
open Real Filter Drift Corner
open scoped Topology

def rate (r n : ℕ) := 1 - 4*((r:ℝ)+1)/scale n

theorem rate_limit (r : ℕ) : Tendsto (rate r) atTop (𝓝 1) := by
  change Tendsto (fun n => rate r n) atTop (𝓝 1)
  simpa [rate] using
    (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := 4*((r:ℝ)+1)) |>.div_atTop scale_limit))

theorem stock_size (K : ℕ) {D : ℝ} (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ m s : ℕ, 0 < m → (m:ℝ) ≤ D * seedCount n →
      regionSize n ≤ m * (s+1) → (K:ℝ) * scale n ≤ s := by
  filter_upwards [reserve zero_lt_one hd,
    scale_limit.eventually (eventually_ge_atTop ((K:ℝ)+1))] with n hn hx
  intro m s hm hm' hs
  have h := (hn.2.2.2.2.2 m (Nat.cast_nonneg _) hm').2
  have hcast : (regionSize n:ℝ) ≤ (m:ℝ)*((s:ℝ)+1) := by exact_mod_cast hs
  rw [one_mul,mul_comm] at h
  have hs' := le_of_mul_le_mul_left (h.trans hcast) (Nat.cast_pos.mpr hm)
  have hx' : 1 ≤ scale n := by linarith
  have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ scale n by linarith)
  linarith [pow_le_pow_right₀ hx' (show 2 ≤ 3 by decide)]

theorem compare {x q : ℝ} {K s a b u v : ℕ} (hq : 0 < q) (hx : 4*q ≤ x)
    (hs : (K:ℝ)*x ≤ s) (ha : |(a:ℝ) - s/q| ≤ s/x) (hb : |(b:ℝ) - s/q| ≤ s/x)
    (hu : u ≤ K) (hv : v ≤ K) :
    u ≤ a ∧ v ≤ b ∧ ∀ j < u,
      (1 - 4*q/x) * ((b+u-j : ℕ) : ℝ) ≤ ((a-j : ℕ) : ℝ) := by
  have hx' : 0 < x := by linarith
  have hk := (le_div_iff₀ hx').mpr hs
  have hρ := (div_le_one hx').mpr hx
  have h0 : 0 ≤ 1 - 4*q/x := by linarith
  have hr : 4*q/x * (s/q) = 4*((s:ℝ)/x) := by field_simp
  have h1 := mul_le_mul_of_nonneg_right hρ (show 0 ≤ (s:ℝ)/q by positivity)
  have ha' := (abs_le.mp ha).1
  have hb' := abs_le.mp hb
  have ua : K ≤ a := by exact_mod_cast (show (K:ℝ) ≤ a by linarith)
  have vb : K ≤ b := by exact_mod_cast (show (K:ℝ) ≤ b by linarith)
  refine ⟨hu.trans ua,hv.trans vb,?_⟩
  intro j hj
  have hj' : j ≤ K := hj.le.trans hu
  have hu' : (u:ℝ) ≤ K := by exact_mod_cast hu
  have hj'' : (j:ℝ) ≤ K := by exact_mod_cast hj'
  rw [Nat.cast_sub (by omega : j ≤ b+u), Nat.cast_add, Nat.cast_sub (hj'.trans ua)]
  calc
    _ ≤ (1 - 4*q/x) * ((s:ℝ)/q + 2*(s/x)) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) j]) h0
    _ ≤ _ := by linarith [show 0 ≤ 4*q/x * ((s:ℝ)/x) by positivity]

#print axioms rate_limit
#print axioms stock_size
#print axioms compare
end Dasef.Stock
