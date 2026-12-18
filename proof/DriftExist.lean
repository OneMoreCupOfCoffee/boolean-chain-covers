import DriftSize

/-! Construct a word-layer margin vector for every cell and offset.
The grid inputs need no assumed monotonicity or existence of margins. -/
noncomputable section
namespace Dasef.Drift
open Finset Words Corner Real Filter Fibre
variable {r K n : ℕ} {T : ℝ}

def boundary (u : Fin r → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if hj : j < r then u ⟨j,hj⟩ else n

theorem realize (u : Fin r → ℕ)
    (h : ∀ i ≤ r, boundary u n i ≤ boundary u n (i+1)) :
    ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧ initial m = u := by
  let m := fun c : Letter r => boundary u n (c.val+1) - boundary u n c.val
  have hp (i : ℕ) (hi : i ≤ r+1) : cumulative m i = boundary u n i := by
    induction i with
    | zero => simp [cumulative,boundary]
    | succ i ih =>
      let c : Letter r := ⟨i,hi⟩
      change cumulative m (c.val+1) = _
      rw [cumulative_step]
      change boundary u n (i+1) - boundary u n i + cumulative m i = _
      rw [ih (by omega), Nat.sub_add_cancel (h i (by omega))]
  refine ⟨m,?_,?_⟩
  · have he := hp (r+1) le_rfl
    rw [cumulative, filter_true_of_mem (fun c _ => c.isLt)] at he
    simpa [boundary] using he
  · funext j
    have he := hp (j.val+1) (by omega)
    simpa [cumulative,initial,cut,Nat.lt_succ_iff,boundary] using he

theorem layer (hK : 0 < K) (hT : 0 ≤ T) (hv : 1 ≤ √(n:ℝ))
    (hz : 2*(T+1)*√(n:ℝ) ≤ (n:ℝ)/(r+1))
    (t : Fin r → Fin K) (a : Fin r → ℕ) (ha : ∀ j, a j ≤ Corner.length T K n) :
    ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧
      ∀ j, initial m j =
        ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ +
          (t j).val * Corner.length T K n + a j := by
  let μ := (n:ℝ)/(r+1)
  let v := √(n:ℝ)
  let u := fun j : Fin r =>
    ⌊((j.val+1:ℝ)*μ) - T*v⌋₊ + (t j).val * Corner.length T K n + a j
  have hp : 0 ≤ μ := by unfold μ; positivity
  have hv' : 0 ≤ v := sqrt_nonneg _
  change 2*(T+1)*v ≤ μ at hz
  have h (i : ℕ) (hi : i ≤ r+1) : |(boundary u n i : ℝ) - i*μ| ≤ (T+1)*v := by
    cases i with
    | zero => simpa [boundary] using (show 0 ≤ (T+1)*v by positivity)
    | succ i =>
      by_cases hl : i < r
      · let j : Fin r := ⟨i,hl⟩
        have he : boundary u n (i+1) = u j := by simp [boundary,hl,j]
        rw [he,Nat.cast_succ]
        exact within hK hT hv (t j) (a j) (ha j) (by
          change 0 ≤ ((i:ℝ)+1)*μ - T*v
          nlinarith [mul_nonneg hT hv', mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp])
      · have he : i = r := by omega
        subst i
        have hμ : ((r:ℝ)+1)*μ = n := by unfold μ; field_simp
        have he' : boundary u n (r+1) = n := by simp [boundary]
        rw [he',Nat.cast_succ,hμ,sub_self,abs_zero]
        positivity
  have hs (i : ℕ) (hi : i ≤ r) : boundary u n i ≤ boundary u n (i+1) := by
    have h₁ := (abs_le.mp (h i (by omega))).2
    have h₂ := (abs_le.mp (h (i+1) (by omega))).1
    rw [Nat.cast_succ] at h₂
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
  obtain ⟨m,hm,he⟩ := realize u hs
  exact ⟨m,hm,fun j => congrFun he j⟩

theorem exists_margins (hK : 0 < K) (hT : 0 < T) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∃ start : Letter r → ℕ, (∑ c, start c = n) ∧
        ∀ j, initial start j = ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊) ∧
      ∀ (t : Fin r → Fin K) (a : Fin r → ℕ), (∀ j, a j ≤ Corner.length T K n) →
        ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧ ∀ j, initial m j =
          ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ +
            (t j).val * Corner.length T K n + a j := by
  filter_upwards [space hK hT zero_lt_one r] with n hn
  obtain ⟨hv,_,hd,_⟩ := hn
  have hz : 2*(T+1)*√(n:ℝ) ≤ (n:ℝ)/(r+1) :=
    (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (r*K))) (sqrt_nonneg _)).trans hd
  refine ⟨?_,layer hK hT.le hv hz⟩
  obtain ⟨m,hm,he⟩ := layer hK hT.le hv hz (fun _ : Fin r => (⟨0,hK⟩ : Fin K))
    (fun _ => 0) (fun _ => Nat.zero_le _)
  exact ⟨m,hm,fun j => by simpa using he j⟩

#print axioms realize
#print axioms layer
#print axioms exists_margins
end Dasef.Drift
