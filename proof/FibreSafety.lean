import FibreUniform

/-! Choose the two-sided threshold and moment order from a single
interior fraction for the global rank of each cut. -/
noncomputable section
namespace Dasef.Fibre
open Finset Layers Words MarkerRate
variable {r : ℕ} (s : Option (Fin r) → ℕ)

def buffer (γ : ℝ) (j : Fin r) := ⌈γ * s (some j)⌉₊

theorem fits_of_fraction (m : Letter r → ℕ) (j : Fin r) (E : Finset (Letter r))
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hb : 8 ≤ γ * s (some j))
    (ha : 2 * γ ≤ ((∑ c ∈ E, m c : ℕ) : ℝ) / (∑ i, s i : ℕ))
    (ha' : ((∑ c ∈ E, m c : ℕ) : ℝ) / (∑ i, s i : ℕ) ≤ 1 - 2 * γ) :
    Fits s m j E (s (some j) - buffer s γ j) γ := by
  let N := s (some j)
  let n := ∑ i, s i
  let a := ∑ c ∈ E, m c
  change 2 * γ ≤ (a : ℝ) / n at ha
  change (a : ℝ) / n ≤ 1 - 2 * γ at ha'
  have hN : N ≤ n := single_le_sum (f := s) (fun i _ => Nat.zero_le _) (mem_univ _)
  have hn : 0 < n := by
    by_contra! he
    have hz : s (some j) = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hb
    norm_num at hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hN
  have ht : (order N γ : ℝ) ≤ γ * N / 4 := Nat.floor_le (by positivity)
  have hnn : 0 ≤ γ * (N : ℝ) := by positivity
  have ha₁ := (le_div_iff₀ hn').mp ha
  have ha₂ := (div_le_iff₀ hn').mp ha'
  have hnγ := mul_le_mul_of_nonneg_left hN' hγ.le
  have hg : γ * (N : ℝ) ≤ N := mul_le_of_le_one_left (by positivity) hγ1
  refine ⟨hn, ?_, hγ, hγ1, hb, ?_, ?_, ?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
  · change 2 * order N γ ≤ n
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · change (N : ℝ) * a / n + γ * N ≤ ((N - buffer s γ j : ℕ) : ℝ) + 1
    have hbuf : buffer s γ j ≤ N := Nat.ceil_le.mpr hg
    have hu := Nat.ceil_lt_add_one hnn
    have hv := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℝ) N)
    rw [Nat.cast_sub hbuf, mul_div_assoc]
    change (N : ℝ) * (a / (n : ℝ)) + γ * N ≤ (N : ℝ) - ⌈γ * N⌉₊ + 1
    linarith

theorem safety_of_fraction (m : Letter r → ℕ) (hm : ∑ c, m c = ∑ i, s i)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hb : ∀ j, 8 ≤ γ * s (some j))
    (hn : 0 < ∑ i, s i)
    (ha : ∀ j, 2 * γ ≤ (initial m j : ℝ) / (∑ i, s i : ℕ) ∧
      (initial m j : ℝ) / (∑ i, s i : ℕ) ≤ 1 - 2 * γ) :
    Safety s m (1 / γ) γ (buffer s γ) := by
  refine ⟨?_, fun j => fits_of_fraction s m j _ hγ hγ1 (hb j) (ha j).1 (ha j).2, ?_⟩
  · intro j
    rw [one_div, le_inv_mul_iff₀ hγ]
    exact Nat.le_ceil _
  · intro j
    have h : ((initial m j : ℝ) / (∑ i, s i : ℕ)) +
        (((∑ c ∈ (cut (some j))ᶜ, m c : ℕ) : ℝ) / (∑ i, s i : ℕ)) = 1 := by
      rw [← add_div, ← Nat.cast_add, initial, sum_add_sum_compl, hm]
      exact div_self (Nat.cast_ne_zero.mpr hn.ne')
    apply fits_of_fraction s m j _ hγ hγ1 (hb j) <;> linarith [(ha j).1,(ha j).2]

#print axioms fits_of_fraction
#print axioms safety_of_fraction
end Dasef.Fibre
