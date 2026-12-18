import CentralCell

/-! A comparison length on the auxiliary layout. All constants here
are fixed before the exterior threshold and central grid are chosen. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

open Real

def Wide (r K n L : ℕ) : Prop :=
  ∀ f : ℕ, blockSize r (buckets K) n ≤ 4*(r+1)*f → 100*L^2 ≤ f

theorem scale (hr : 0 < r) (hb : 0 < buckets K) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 1 ≤ L ∧ (L:ℝ) ≤ √(n:ℝ) ∧
      √(n:ℝ) ≤ A*L ∧ Wide r K n L := by
  let D := 2*r*buckets K * (4*(r+1))
  have hd : 0 < D := by unfold D; positivity
  let a : ℝ := 100*D
  have ha : 1 ≤ a := by
    have : (1:ℝ) ≤ D := by exact_mod_cast hd
    unfold a
    linarith
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine ⟨2*a,by positivity,?_⟩
  have hs := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [block_bounds hr hb,hs.eventually (eventually_ge_atTop a)] with n hn hu
  change a ≤ √(n:ℝ) at hu
  let L := ⌊√(n:ℝ)/a⌋₊
  have hl : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one,one_le_div hp]; exact hu)
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have he : (L:ℝ)*a ≤ √(n:ℝ) := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have ht : √(n:ℝ) < ((L:ℝ)+1)*a := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨L,hl,?_,?_,?_⟩
  · exact (le_mul_of_one_le_right (by positivity) ha).trans he
  · nlinarith
  intro f hf
  have hn' : n ≤ D*f := hn.1.trans (by
    unfold D
    rw [mul_assoc (2*r*buckets K) (4*(r+1)) f]
    exact Nat.mul_le_mul_left _ hf)
  have hsq : ((L:ℝ)*a)^2 ≤ n :=
    (pow_le_pow_left₀ (by positivity) he 2).trans_eq (sq_sqrt (by positivity))
  have hnr : (n:ℝ) ≤ (D:ℝ)*f := by exact_mod_cast hn'
  have hmul : (100:ℝ)*L^2 ≤ f := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by positivity)
    calc
      _ = (L:ℝ)^2*a := by unfold a; ring
      _ ≤ (L:ℝ)^2*a^2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ ≤ _ := by rw [← mul_pow]; exact hsq.trans hnr
  exact_mod_cast hmul

#print axioms scale
end Dasef.Outer
