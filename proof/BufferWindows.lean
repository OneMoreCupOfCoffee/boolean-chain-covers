import BufferCenter
import BufferDrift

/-! The curvature window contains the complete typical box for every
replica and every ordinary assignment of the prescribed size. -/
noncomputable section
namespace Dasef.Buffer
open Real Finset Corner Words Filter Geometry

structure Space (r B n d : ℕ) (T : ℝ) : Prop where
  hn : 0 < n
  hr : 0 < r
  hb : 0 < B
  ht : 0 ≤ T
  wide : Wide r n d T
  lo : x n^18/2 ≤ (extra r B n:ℝ)
  hi : (extra r B n:ℝ) ≤ ((r:ℝ)+1)*x n^18
  ref : 2 ≤ lower r B * x n
  gap : 1 + (drift r d T+1) + (2*(d:ℝ)+2)*jump r T ≤ x n

variable {r B n d K : ℕ} {T : ℝ}
theorem spacious (hr : 0 < r) (hb : 0 < B) (ht : 0 ≤ T) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Space r B n d T := by
  filter_upwards [eventually_gt_atTop 0,wide r d T,extra_bounds hr hb,
    x_limit.eventually (eventually_ge_atTop (2 / lower r B)),
    x_limit.eventually (eventually_ge_atTop
      (1+(drift r d T+1)+(2*(d:ℝ)+2)*jump r T))]
    with n hn hw he hl hg
  exact ⟨hn,hr,hb,ht,hw,he.1,he.2,(div_le_iff₀' (lower_pos hr hb)).mp hl,hg⟩

variable {I : Type} [Fintype I] (s : Space r B n d T) (hi : Fintype.card I = r*B)

include s hi in
theorem window (j : Index I (Letter r) (Letter r)) :
    2*radius n j ≤ mean (main r B n) (special r B n) j := by
  have hl := lower_pos s.hr s.hb
  have hc : 0 ≤ drift r d T + 1 := by linarith [drift_nonneg r d s.ht]
  have hh : 0 ≤ jump r T := by unfold jump; have := s.ht; positivity
  rcases reference s.hr s.hb hi s.lo s.wide.one j with h | h
  · rw [h.2]
    exact (Envelopes.room (a:=20) (b:=19) (e:=18) (d:=0) s.wide.one hc hh
      (Nat.cast_nonneg d) (by decide) (by decide) (by decide) hl h.1
      (by rw [abs_zero]; positivity) s.ref s.gap).1
  · rw [h.2]
    exact (Envelopes.room (a:=18) (b:=14) (e:=10) (d:=0) s.wide.one hc hh
      (Nat.cast_nonneg d) (by decide) (by decide) (by decide) hl h.1
      (by rw [abs_zero]; positivity) s.ref s.gap).1

include s hi in
theorem windows (m : Letter r → ℕ)
    (hm : ∀ i, |(m i:ℝ) - (n:ℝ)/((r:ℝ)+1)| ≤ drift r d T*√(n:ℝ))
    (j : Index I (Letter r) (Letter r)) :
    let H := jump r T * √(n:ℝ)
    x n^12 + |Typical.centerState (rows r B n) m j -
       mean (main r B n) (special r B n) j| + d*H ≤
       radius n j - ((d:ℝ)+2)*H := by
  have hh : 0 ≤ jump r T := by unfold jump; have := s.ht; positivity
  have hx := s.wide.one
  have hx0 : 0 < x n := by linarith
  have hc := drift_nonneg r d s.ht
  have hc' : 0 ≤ drift r d T + 1 := by positivity
  have hl := lower_pos s.hr s.hb
  have hw (i : Letter r) (b : Option I) :
      |Concentration.center (rows r B n) m b i - (rows r B n b:ℝ)/((r:ℝ)+1)| ≤
      drift r d T * x n^10 := by
    rw [ten]; exact (center_bound hi s.hn m b i).trans (hm i)
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 10 ≤ 18)) hc
  dsimp only
  rw [← ten]
  rcases j with ⟨i,c⟩ | c | c
  · have he : |Concentration.center (rows r B n) m (some i) c - main r B n| ≤
        (drift r d T + 1) * x n^18 := by
      refine (abs_sub_le _ ((blockSize r B n:ℝ)/((r:ℝ)+1)) _).trans ?_
      have hh' := hw c (some i)
      rw [rows] at hh'
      linarith [correction s.hr s.hb s.hi]
    have hmain : lower r B*x n^20 ≤ main r B n := by rw [main_eq s.hr s.hb]; linarith [show 0 ≤ lower r B*x n^20 by positivity]
    exact (Envelopes.room (b:=19) (a:=20) (e:=18) hx hc' hh (Nat.cast_nonneg d)
      (by decide) (by decide) (by decide) hl hmain he s.ref s.gap).2
  · have hsp : lower r B*x n^18 ≤ special r B n c := by
      have hI : 1 ≤ (r:ℝ)*(B:ℝ) := by exact_mod_cast (show 1 ≤ r*B from Nat.mul_pos s.hr s.hb)
      have hB := s.hb
      have hr := s.hr
      rw [lower,special,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
      have hf := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (extra r B n)) hI)
        (show 0 ≤ (r:ℝ)+1 by positivity)
      linarith [mul_le_mul_of_nonneg_right s.lo (show 0 ≤ (r:ℝ)+1 by positivity)]
    have he := (hw c none).trans
      (mul_le_mul_of_nonneg_right (show drift r d T ≤ drift r d T + 1 by linarith) (by positivity))
    exact (Envelopes.room (b:=14) (a:=18) (e:=10) hx hc' hh (Nat.cast_nonneg d)
      (by decide) (by decide) (by decide) hl hsp he s.ref s.gap).2
  · have he : |(m c:ℝ) - (Fintype.card I:ℝ)*main r B n| ≤ (drift r d T+1)*x n^18 := by
      rw [margin_eq s.hr s.hb hi]
      have hm' := hm c
      rw [← ten] at hm'
      linarith [show 0 < x n^18 by positivity]
    have hmain : lower r B*x n^20 ≤ (Fintype.card I:ℝ)*main r B n := by
      have hI : (1:ℝ) ≤ Fintype.card I := by rw [hi]; exact_mod_cast (show 1 ≤ r*B from Nat.mul_pos s.hr s.hb)
      refine le_trans ?_ (le_mul_of_one_le_left (show 0 ≤ main r B n by unfold main; positivity) hI)
      rw [main_eq s.hr s.hb]; linarith [show 0 ≤ lower r B*x n^20 by positivity]
    exact (Envelopes.room (b:=19) (a:=20) (e:=18) hx hc' hh (Nat.cast_nonneg d)
      (by decide) (by decide) (by decide) hl hmain he s.ref s.gap).2

#print axioms spacious
#print axioms window
#print axioms windows
end Dasef.Buffer
