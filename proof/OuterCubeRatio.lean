import OuterCubeBase

/-! Uniform local lower bounds on binomial ranks, with natural
number arithmetic throughout. The comparison may cross the midpoint. -/
namespace Dasef.Outer

private theorem adjacent (f k L : ℕ) (hf : 8 * L ^ 2 ≤ f) (hk : k + 1 ≤ f / 2 + L) :
    (2 * L - 1) * f.choose k ≤ 2 * L * f.choose (k + 1) := by
  have hc : (2 * L - 1) * (f / 2 + L) ≤ 2 * L * (f / 2 - L) := by
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_add,Nat.one_mul,Nat.mul_assoc 2 L L,← Nat.pow_two]
    omega
  have he : (2 * L - 1) * (k + 1) ≤ 2 * L * (f - k) :=
    (Nat.mul_le_mul_left _ hk).trans (hc.trans (Nat.mul_le_mul_left _ (by omega)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  calc
    _ = (2 * L - 1) * (k + 1) * f.choose k := Nat.mul_right_comm _ _ _
    _ ≤ 2 * L * (f - k) * f.choose k := Nat.mul_le_mul_right _ he
    _ = _ := by rw [Nat.mul_right_comm (2 * L),Nat.mul_assoc (2 * L),
      Nat.mul_assoc (2 * L),Nat.choose_succ_right_eq f k]

private theorem cumulative (f p L : ℕ) (hf : 8 * L ^ 2 ≤ f) (hp : p ≤ f / 2)
    (d : ℕ) (hd : d ≤ L) :
    (2 * L - d) * f.choose p ≤ 2 * L * f.choose (p + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : 2 * L - d = (2 * L - (d + 1)) + 1 := by omega
    have hc : 2 * L * (2 * L - (d + 1)) ≤ (2 * L - 1) * (2 * L - d) := by
      rw [he,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
      omega
    have hs := adjacent f (p+d) L hf (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * L by omega)
    rw [← Nat.mul_assoc]
    calc
      _ ≤ (2 * L - 1) * (2 * L - d) * f.choose p := Nat.mul_le_mul_right _ hc
      _ ≤ (2 * L - 1) * (2 * L * f.choose (p+d)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ih (by omega))
      _ = 2 * L * ((2 * L - 1) * f.choose (p+d)) := Nat.mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left (2 * L) hs

theorem forward (f p L : ℕ) (hL : 1 ≤ L) (hf : 8 * L ^ 2 ≤ f)
    (hp : p ≤ f / 2) (d : ℕ) (hd : d ≤ L) :
    p + d ≤ f ∧ f.choose p ≤ 2 * f.choose (p + d) := by
  have hl := Nat.le_self_pow (n := 2) (by decide) L
  refine ⟨by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ ≤ (2 * L - d) * f.choose p := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * L * f.choose (p + d) := cumulative f p L hf hp d hd
    _ = _ := by rw [Nat.mul_comm 2 L,Nat.mul_assoc]

#print axioms forward
end Dasef.Outer
