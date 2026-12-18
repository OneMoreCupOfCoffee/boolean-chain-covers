import Bridge
import Support

/-! Every partial sum of replica moves preserves row sizes. Its new margins
depend only on the number of replicas. Individual injections can be different. -/

noncomputable section
namespace Dasef.Shifts

open Finset Projection Geometry Support

variable {Q I ι : Type} [Fintype Q]

theorem shift_total [Fintype I] {m m' : Q → ℕ} {d : State I Q}
    (hd : Shift m m' d) : ∑ q, m' q = ∑ q, m q := by
  have hzero : (∑ q, d (margin q)) = 0 := by
    simp_rw [← hd.2.1]
    rw [sum_comm]
    exact sum_eq_zero fun b _ => hd.1 b
  have h : (∑ q, (m' q : ℤ)) = ∑ q, (m q : ℤ) := by
    simp_rw [← hd.2.2, sum_add_distrib, hzero, add_zero]
  exact_mod_cast h

/-- Coordinate bound including shifts of either sign and the empty subset. -/
theorem abs_partial {J : Type} {V T : Finset ι} (hT : T ⊆ V)
    {H : ℝ} (hH : 0 ≤ H) {d : ι → J → ℤ} (hd : ∀ i j, |(d i j : ℝ)| ≤ H) (j : J) :
    |(((∑ i ∈ T, d i) j : ℤ) : ℝ)| ≤ (V.card : ℝ) * H := by
  rw [Finset.sum_apply, Int.cast_sum]
  calc
    _ ≤ ∑ _i ∈ T, H := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hd i j)
    _ = (T.card : ℝ) * H := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hT) hH

variable (G D R : Type) [Fintype G] [Fintype D] [Fintype R]
    [DecidableEq G] [DecidableEq R] {P S : Type} [Fintype S]
    {M : P → S → Type} [∀ p i, Fintype (M p i)]

/-- One assignment preserves every row and changes the margin vector by `u`. -/
theorem step_sums (w : ∀ p, (Σ i, M p i) → Q → ℤ) (u : Q → ℤ)
    (hw : ∀ p j, ∑ q, w p j q = 0) (hu : ∀ p, ∑ j, w p j = u)
    (a : Draw G R M) :
    (∀ b, ∑ q, Bridge.step G D R w a (cell b q) = 0) ∧
    (∀ q, ∑ b, Bridge.step G D R w a (cell b q) = u q) ∧
    (∀ q, Bridge.step G D R w a (margin q) = u q) := by
  have hcol (q : Q) : ∑ b, entries D w a (b,q) = u q := by
    have h := congrFun ((sum_raw D (w a.1) a.2).trans (hu a.1)) q
    rw [Finset.sum_apply] at h
    exact h
  refine ⟨?_, ?_, hcol⟩
  · intro b
    rcases b with _ | (b | b)
    · simp [Bridge.step, cell, move]
    · change ∑ q, load (w a.1) a.2 b q = 0
      simp only [load, Finset.sum_apply]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      by_cases he : place a.2 j = b <;> simp [he, hw]
    · simp [Bridge.step, cell, move, entries, raw]
  · intro q
    rw [Fintype.sum_option]
    change 0 + ∑ b, entries D w a (b,q) = u q
    rw [zero_add, hcol]

/-- For every tuple of draws the target margin is `m + |T| u`. The only
sign requirement here is that this integer vector give valid natural counts. -/
theorem partial_shift (size : Option (Block G D R) → ℕ) (m : Q → ℕ)
    (hm : ∑ q, m q = ∑ b, size b)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (u : Q → ℤ)
    (hw : ∀ p j, ∑ q, w p j q = 0) (hu : ∀ p, ∑ j, w p j = u)
    (V : Finset ι) (hn : ∀ k : ℕ, k ≤ V.card → ∀ q, 0 ≤ (m q : ℤ) + k * u q)
    (T : Finset ι) (hT : T ⊆ V) (a : ι → Draw G R M) :
    ∃ m' : Q → ℕ, (∑ q, m' q = ∑ b, size b) ∧
      Shift m m' (∑ i ∈ T, Bridge.step G D R w (a i)) ∧
      (∀ q, (m' q : ℤ) = (m q : ℤ) + T.card * u q) := by
  let m' (q : Q) := ((m q : ℤ) + T.card * u q).toNat
  have hm' (q : Q) : (m' q : ℤ) = (m q : ℤ) + T.card * u q :=
    Int.toNat_of_nonneg (hn T.card (card_le_card hT) q)
  let d := ∑ i ∈ T, Bridge.step G D R w (a i)
  have he (i : ι) := step_sums G D R w u hw hu (a i)
  have hmar (q : Q) : d (margin q) = T.card * u q := by
    unfold d
    rw [Finset.sum_apply]
    calc
      _ = ∑ _i ∈ T, u q := sum_congr rfl fun i _ => (he i).2.2 q
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hd : Shift m m' d := by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      simp only [d, Finset.sum_apply]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => (he i).1 b
    · intro q
      rw [hmar]
      simp only [d, Finset.sum_apply]
      rw [sum_comm]
      calc
        _ = ∑ _i ∈ T, u q := sum_congr rfl fun i _ => (he i).2.1 q
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    · intro q
      rw [hmar, hm']
  exact ⟨m', (shift_total hd).trans hm, hd, hm'⟩

#print axioms shift_total
#print axioms abs_partial
#print axioms step_sums
#print axioms partial_shift

end Dasef.Shifts
