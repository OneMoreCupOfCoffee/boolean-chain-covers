import Corner

/-! Finite replacement for the moment comparison of Appendix A, §5,
for the specific union of two families of exceptional skeletons. -/
noncomputable section
namespace Dasef.Corner
open Finset Chains
open scoped Classical
variable {I : Type} [Fintype I]

def tiles (b : I → Band) : ℝ := ∏ j, ((b j).count : ℝ)
def words (b : I → Band) (c : I → Bool) : ℝ := ∏ j, size (b j) (c j)
def pick (b : I → Band) (j : I) := high (b j)

theorem compare (b : I → Band) (c : I → Bool) {γ θ : ℝ}
    (hγ' : γ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hr : (Fintype.card I : ℝ) * γ ≤ θ / 2)
    (h : ∀ i, (1-γ) * ((b i).count : ℝ) ≤ size (b i) (c i)) :
    tiles b ≤ (1+θ) * words b c := by
  have hb (n : ℕ) : 1 - (n : ℝ)*γ ≤ (1-γ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg γ)]
  have hm : (1-γ)^(Fintype.card I) * tiles b ≤ words b c := by
    unfold tiles words
    rw [← card_univ, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => mul_nonneg (by linarith) (by positivity)) (fun i _ => h i)
  have hscale : 1 ≤ (1+θ) * (1-γ)^(Fintype.card I) := by
    have ha : 1 - θ/2 ≤ (1-γ)^(Fintype.card I) :=
      (sub_le_sub_left hr 1).trans (hb _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+θ by positivity))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by unfold tiles; positivity) hscale

/-- Charge the earlier failures at the low corner. Charge a large
current multiplier at the selected corner. These are skeleton counts,
so no tile is required to contain any corner word. -/
theorem charge (b : I → Band) (E : Prop) {γ θ D : ℝ}
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hD : 0 ≤ D)
    (hr : (Fintype.card I : ℝ)*γ ≤ θ/2)
    (hs : ∀ i, narrow (b i) D γ) :
    (if E ∨ (1+θ) * words b (fun _ => false) < tiles b then tiles b else 0) ≤
      (1+θ) * ((if E then words b (fun _ => false) else 0) +
        ∑ c : I → Bool, if ∃ j, ¬ balanced (b j) (c j) D then words b c else 0) := by
  have hw (c) : 0 ≤ words b c := by unfold words size; positivity
  have hp : 0 ≤ (if E then words b (fun _ => false) else 0) := by split <;> first | exact hw _ | exact le_rfl
  have ht (c : I → Bool) :
      0 ≤ if ∃ j, ¬ balanced (b j) (c j) D then words b c else 0 := by split <;> first | exact hw _ | exact le_rfl
  split
  next he =>
    by_cases hb : ∀ j, balanced (b j) (pick b j) D
    · have h := compare b (fun _ => false) hγ' hθ hθ' hr
        (fun i => from_low (b i) hD (hs i) (hb i))
      rw [ite_eq_left (he.resolve_right (not_lt.mpr h))]
      exact h.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sum_nonneg fun c _ => ht c)) (by positivity))
    · rw [not_forall] at hb
      refine (compare b (pick b) hγ' hθ hθ' hr
        (fun i => from_corner (b i) hD hγ (hs i))).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (le_add_of_nonneg_left hp)
      have h := single_le_sum (s := univ) (fun c _ => ht c) (mem_univ (pick b))
      rw [ite_eq_left hb] at h
      exact h
  next => exact mul_nonneg (by positivity) (add_nonneg hp (sum_nonneg fun c _ => ht c))

#print axioms compare
#print axioms charge
end Dasef.Corner
