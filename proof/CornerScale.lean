import Corner

/-! The threshold D = 4 t⁴ √s, for t = K^(1/16) and block size s.
A single numerical bound makes both the low and the corner estimates work. -/
noncomputable section
namespace Dasef.Corner
open Chains

theorem width {t T v u r B K : ℝ} (ht : 1 ≤ t) (hT : 0 ≤ T)
    (hu : 0 < u) (hr : 1 ≤ r) (hB : B ≤ 2*t^20)
    (hk : K = t^16) (hs : v^2 ≤ 2*r*B*u^2)
    {w : ℕ} (hw : (w : ℝ) ≤ 2*T*v/K) :
    (w : ℝ) ≤ 4*r*T*u/t^6 := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have hv' : v ≤ 2*r*t^10*u := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hs.trans ?_
    calc
      _ ≤ 2*r*(2*t^20)*u^2 := by gcongr
      _ ≤ (2*r*t^10*u)^2 := by
        have hz := mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith)
          (show 0 ≤ 4*t^20*u^2 by positivity)
        linarith
  rw [hk] at hw
  refine hw.trans ?_
  calc
    _ ≤ 2*T*(2*r*t^10*u)/t^16 := by gcongr
    _ = _ := by field_simp; ring

theorem narrow_scale (b : Band) {r t u C H : ℝ} (hr : 1 ≤ r)
    (ht : 1 ≤ t) (hu : 0 < u) (hc : 0 < C) (hh : 0 ≤ H)
    (hlarge : 2*r*C*H*(4+2*H) ≤ t)
    (hw : (b.w : ℝ) ≤ H*u/t^6) (hz : u^2 ≤ C*(b.k+1)) :
    narrow b (4*t^4*u) (1/(2*r*t)) := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hw' : (b.w : ℝ) ≤ H*t^4*u := by
    refine hw.trans ?_
    rw [div_le_iff₀ (by positivity : 0 < t^6)]
    calc
      _ ≤ H*u*t^10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
      _ = _ := by ring
  unfold narrow
  calc
    _ ≤ H*u/t^6 * (4*t^4*u + 2*(H*t^4*u)) := by gcongr
    _ = H*(4+2*H)*u^2/t^2 := by field_simp
    _ ≤ H*(4+2*H)*(C*(b.k+1))/t^2 := by gcongr
    _ = (2*r*C*H*(4+2*H)) * ((b.k+1)/(2*r*t^2)) := by field_simp
    _ ≤ t * ((b.k+1)/(2*r*t^2)) := by gcongr
    _ = _ := by field_simp

/-- Concrete band width and bucket count with the draft's rounding. -/
theorem rounded {K n s r : ℕ} {T t u v : ℝ}
    (ht : 1 ≤ t) (hk : (K : ℝ) = t^16) (hT : 0 ≤ T)
    (hv : 0 ≤ v) (hn : (n:ℝ) = v^2) (hu : 0 < u) (hus : (s:ℝ) = u^2) (hr : 1 ≤ r)
    (hs : n ≤ 2 * r * ⌈t^20⌉₊ * s) :
    ((⌊2*T*v/K⌋₊ - 1 : ℕ) : ℝ) ≤ 4*r*T*u/t^6 := by
  have hB : (⌈t^20⌉₊ : ℝ) ≤ 2*t^20 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ t^20 by positivity),
      one_le_pow₀ (n := 20) ht]
  have h : (n : ℝ) ≤ 2*(r:ℝ)*(⌈t^20⌉₊:ℝ)*s := by exact_mod_cast hs
  rw [hn,hus] at h
  exact width ht hT hu (by exact_mod_cast hr) hB hk h
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity)))

#print axioms width
#print axioms narrow_scale
#print axioms rounded
end Dasef.Corner
