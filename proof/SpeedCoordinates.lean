import CornerReady
import MixDisplacement
import Shifts

/-! Uniform absolute bounds on each displacement. No distribution on
tables is needed. Each placement is injective even in colliding slots. -/
noncomputable section
namespace Dasef.Speed
open Corner Finset Words Projection Real
open scoped Classical
variable {r K n w : ℕ} {T : ℝ}

theorem delta_abs (j : Fin r) (i : Letter r) : |(Mix.delta w j i : ℝ)| ≤ w := by
  unfold Mix.delta
  split_ifs <;> simp

theorem width_bound (ht : 0 ≤ T) :
    ((length T K n - 1 : ℕ) : ℝ) ≤ 2*T*√(n:ℝ)/K :=
  (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

theorem total_coordinate (t : Fin r → Fin K) (ht : 0 ≤ T) (hk : 0 < K)
    (c : Letter r) :
    |(Mix.total t (length T K n - 1) c : ℝ)| ≤ 2*(r:ℝ)*T*√(n:ℝ) := by
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  rw [Mix.total, Finset.sum_apply, Int.cast_sum]
  calc
    _ ≤ ∑ _j : Fin r, 2*T*√(n:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul (show ((t j).val:ℝ) ≤ K by exact_mod_cast (t j).isLt.le)
        (delta_abs j c) (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
      rw [mul_comm]
      exact (le_div_iff₀ hk').mp (width_bound ht)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- A loaded block is empty or receives exactly one move. -/
theorem load_abs {G R S : Type} [DecidableEq G] [DecidableEq R] [Fintype S]
    {M : S → Type} [∀ i, Fintype (M i)]
    (u : (Σ i, M i) → Letter r → ℤ) (a : Assignment G R M)
    {h : ℝ} (hp : 0 ≤ h) (hb : ∀ m c, |(u m c : ℝ)| ≤ h)
    (b : G × R) (c : Letter r) :
    |(load u a b c : ℝ)| ≤ h := by
  by_cases he : ∃ m, place a m = b
  · obtain ⟨m,rfl⟩ := he
    have hl : load u a (place a m) = u m := by
      rw [load, sum_eq_single m]
      · simp
      · exact fun i _ hi => ite_eq_right ((place a).injective.ne hi)
      · simp
    rw [hl]
    exact hb _ _
  · have hh (m) : place a m ≠ b := fun e => he ⟨m,e⟩
    simpa [load, hh] using hp

theorem step_abs {G D R S P : Type} [Fintype G] [Fintype D] [Fintype R] [Fintype S]
    [DecidableEq G] [DecidableEq R] {M : P → S → Type} [∀ p i, Fintype (M p i)]
    (u : ∀ p, (Σ i, M p i) → Letter r → ℤ) (v : Letter r → ℤ)
    (hs : ∀ p j, ∑ c, u p j c = 0) (hv : ∀ p, ∑ m, u p m = v)
    {h : ℝ} (hp : 0 ≤ h)
    (hb : ∀ p m c, |(u p m c : ℝ)| ≤ h) (hd : ∀ c, |(v c : ℝ)| ≤ h)
    (a : Draw G R M) (i : Bridge.J G D R (Letter r)) :
    |(Bridge.step G D R u a i : ℝ)| ≤ h := by
  rcases i with ⟨b|b,c⟩ | i | c
  · exact load_abs _ a.2 hp (hb a.1) b c
  · simpa [Bridge.step,Geometry.move,Geometry.entries,raw] using hp
  · simpa [Bridge.step,Geometry.move] using hp
  · change |(Bridge.step G D R u a (Support.margin c) : ℝ)| ≤ h
    rw [(Shifts.step_sums G D R u v hs hv a).2.2 c]
    exact hd c

#print axioms delta_abs
#print axioms width_bound
#print axioms total_coordinate
#print axioms load_abs
#print axioms step_abs
end Dasef.Speed
