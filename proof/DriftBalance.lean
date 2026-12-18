import FibreRate

/-! Exact balanced residue maps exist for all finite nonempty alphabets
and all row sizes. No divisibility or group-law hypothesis is needed. -/
noncomputable section
namespace Dasef.Drift
open Finset Layers MarkerHash

variable (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]

theorem balanced_row (n : ℕ) :
    ∃ ρ : Fin n → A, ∀ b,
      |((positions ρ b).card : ℝ) - (n:ℝ) / Fintype.card A| ≤ 1 := by
  let M := Fintype.card A
  let q := n / M
  let u := n % M
  have hM : 0 < M := Fintype.card_pos
  have hrem : u < M := Nat.mod_lt n hM
  have he : u + M*q = n := Nat.mod_add_div n M
  obtain ⟨E,_,hE⟩ := exists_subset_card_eq (s := (univ : Finset A)) (n := u)
    (by rw [card_univ]; exact hrem.le)
  let k := fun b : A => (if b ∈ E then 1 else 0) + q
  have hk : ∑ b, k b = Fintype.card (Fin n) := by
    unfold k
    rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    have h : univ.filter (fun b => b ∈ E) = E := by ext; simp
    rw [h,hE]
    exact he
  have hpos : 0 < (words (Fin n) k).card := by
    rw [words_card k hk]
    exact Nat.multinomial_pos _ _
  obtain ⟨ρ,hρ⟩ := card_pos.mp hpos
  have ht := mem_words k ρ |>.mp hρ
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have he' : (u:ℝ) + M*(q:ℝ) = n := by exact_mod_cast he
  have hu : (u:ℝ) < M := Nat.cast_lt.mpr hrem
  have hs : (q:ℝ) ≤ (n:ℝ)/M := by
    rw [le_div_iff₀ hM']
    linarith [Nat.cast_nonneg (α := ℝ) u]
  have hl : (n:ℝ)/M ≤ (q:ℝ) + 1 := by
    rw [div_le_iff₀ hM']
    linarith
  refine ⟨ρ,fun b => ?_⟩
  have hc : (positions ρ b).card = k b := by
    simpa only [positions,tally,Fintype.card_subtype] using congrFun ht b
  rw [hc, abs_le]
  change _ ≤ (k b:ℝ) - (n:ℝ)/M ∧ (k b:ℝ) - (n:ℝ)/M ≤ _
  unfold k
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem balanced {r : ℕ} (s : Option (Fin r) → ℕ) :
    ∃ ρ : ∀ j, Fin (s (some j)) → A, Fibre.Balanced s ρ := by
  choose ρ h using fun j => balanced_row A (s (some j))
  exact ⟨ρ,h⟩

#print axioms balanced_row
#print axioms balanced
end Dasef.Drift
