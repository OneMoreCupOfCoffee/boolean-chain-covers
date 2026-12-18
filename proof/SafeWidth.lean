import ReserveBand

/-! Quarter-width room suffices simultaneously for both current endpoints. -/
noncomputable section
namespace Dasef.Safe
open Corner Filter Real Chains
variable {r K n s a b w l : ℕ} {T : ℝ}

theorem double_length (T : ℝ) (K n : ℕ) (ht : 0 ≤ T) :
    2*length T K n ≤ length (2*T) K n := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left
    (Nat.floor_le (show 0 ≤ 2*T*√(n:ℝ)/K by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem quarter_width (hr : 0 < r) (hK : 0 < K) (ht : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop,
      ((length T K n - 1 : ℕ):ℝ) ≤ ((blockSize r (buckets K) n:ℝ) / ((r:ℝ)+1)) / 4 := by
  filter_upwards [ReserveBand.grows hr hK (show 0 ≤ 2*T by positivity)] with n hb
  have hw := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(r+1))).mp
    ((double_length T K n ht).trans hb)
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
  rw [div_div,le_div_iff₀ (by positivity)]
  have hh : 2*(length T K n:ℝ)*(2*((r:ℝ)+1)) ≤ (blockSize r (buckets K) n:ℝ) := by
    exact_mod_cast hw
  linarith

theorem safety (r : ℕ)
    (ha : 9/10*((s:ℝ)/((r:ℝ)+1)) ≤ a ∧ (a:ℝ) ≤ 11/10*((s:ℝ)/((r:ℝ)+1)))
    (hb : 9/10*((s:ℝ)/((r:ℝ)+1)) ≤ b ∧ (b:ℝ) ≤ 11/10*((s:ℝ)/((r:ℝ)+1)))
    (hw : (w:ℝ) ≤ ((s:ℝ)/((r:ℝ)+1))/4) (hl : l ≤ w) :
    l ≤ a ∧ a-l+w ≤ a+b ∧ s ≤ 4*(r+1)*(a+b) ∧
      a+b ≤ 4*(a-l) ∧ 4*(a-l+w) ≤ 3*(a+b) := by
  have hn : 0 ≤ (s:ℝ)/((r:ℝ)+1) := by positivity
  have h₁ : 4*w+(a+b) ≤ 4*a := by
    exact_mod_cast (show 4*(w:ℝ)+((a:ℝ)+b) ≤ 4*a by linarith [ha.1,ha.2,hb.2])
  have h₂ : 4*w+(a+b) ≤ 4*b := by
    exact_mod_cast (show 4*(w:ℝ)+((a:ℝ)+b) ≤ 4*b by linarith [hb.1,hb.2,ha.2])
  have h₃ : s ≤ 4*(r+1)*(a+b) := by
    have he : (s:ℝ)/((r:ℝ)+1) ≤ 4*((a:ℝ)+b) := by linarith [ha.1,hb.1]
    have hh := (div_le_iff₀ (by positivity)).mp he
    exact_mod_cast (show (s:ℝ) ≤ 4*((r:ℝ)+1)*((a:ℝ)+b) by linarith)
  omega

theorem certified_band (r : ℕ)
    (ha : 9/10*((s:ℝ)/((r:ℝ)+1)) ≤ a ∧ (a:ℝ) ≤ 11/10*((s:ℝ)/((r:ℝ)+1)))
    (hb : 9/10*((s:ℝ)/((r:ℝ)+1)) ≤ b ∧ (b:ℝ) ≤ 11/10*((s:ℝ)/((r:ℝ)+1)))
    (hw : (w:ℝ) ≤ ((s:ℝ)/((r:ℝ)+1))/4) (hl : l ≤ w) :
    ∃ B : Band, B.f = a+b ∧ B.w = w ∧ a = B.k+l ∧
      s ≤ 4*(r+1)*B.f ∧ B.f ≤ 4*B.k ∧ 4*(B.k+B.w) ≤ 3*B.f := by
  obtain ⟨hla,hf,h₁,h₂,h₃⟩ := safety r ha hb hw hl
  exact ⟨⟨a+b,a-l,w,hf⟩,rfl,rfl,(Nat.sub_add_cancel hla).symm,h₁,h₂,h₃⟩

#print axioms double_length
#print axioms quarter_width
#print axioms safety
#print axioms certified_band
end Dasef.Safe
