import CornerReady

/-! Floor lengths grow for fixed positive parameters. The corresponding
half-open integer interval is the union of the offset cells. -/
noncomputable section
namespace Dasef.Central
open Filter Real Corner

variable {K : ℕ} {T : ℝ}

theorem length_at_top (hK : 0 < K) (hT : 0 < T) : Tendsto (length T K) atTop atTop := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [hs.eventually (eventually_ge_atTop ((m:ℝ)*K/(2*T)))] with n h
  apply Nat.le_floor
  rw [le_div_iff₀ (Nat.cast_pos.mpr hK),mul_comm (2*T)]
  exact (div_le_iff₀ (by positivity : 0 < 2*T)).mp h

theorem eventual_length (hK : 0 < K) (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ length T K n :=
  (length_at_top hK hT).eventually (eventually_ge_atTop 2)

theorem split_rank {b z L : ℕ} (hl : 0 < L) (h : b ≤ z ∧ z < b + K * L) :
    ∃ k : Fin K, ∃ l : ℕ, l ≤ L-1 ∧ z = b + k.val * L + l := by
  have he := Nat.mod_add_div (z-b) L
  rw [mul_comm L] at he
  have hk : (z-b) / L < K := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_right L hn
    omega
  have hmod := Nat.mod_lt (z-b) hl
  refine ⟨⟨_,hk⟩,(z-b) % L,by omega,?_⟩
  change z = b + (z-b) / L * L + (z-b) % L
  omega

theorem join_rank {b z L l : ℕ} (hl : 0 < L) (k : Fin K) (ha : l ≤ L-1)
    (h : z = b + k.val * L + l) :
    b ≤ z ∧ z < b + K * L := by
  have hmul := Nat.mul_le_mul_right L k.isLt
  rw [Nat.succ_mul] at hmul
  omega

#print axioms length_at_top
#print axioms eventual_length
#print axioms split_rank
#print axioms join_rank
end Dasef.Central
