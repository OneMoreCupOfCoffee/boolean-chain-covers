import Endpoint
import Seeds

/-! # A single deterministic orientation table for a finite test family -/

noncomputable section
namespace Dasef.Selection
open Finset Real Designation Designation.Block

variable {Ω : Type} [Fintype Ω] {law : Ω → ℝ} {h δ : ℝ} {d : ℕ}

open scoped Classical in
/-- The d observations in one test have a product law. This is a marginal of
one joint distribution on complete tables, shared by all tests. -/
def Marginal {S : Type} (law : Ω → ℝ) (sample : Ω → Fin d → S) (p : S → ℝ) : Prop :=
  ∀ a, (∑ ω ∈ univ.filter (fun ω => sample ω = a), law ω) = Seeds.mass p a

structure Test (law : Ω → ℝ) (d : ℕ) (h : ℝ) where
  S : Type
  [finite : Fintype S]
  p : S → ℝ
  X : S → ℝ
  sample : Ω → Fin d → S
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  mean : ∑ a, p a * X a = 1
  bounded : ∀ a, X a ∈ Set.Icc 0 h
  marginal : Marginal law sample p

def Test.fails (t : Test law d h) (δ : ℝ) (ω : Ω) : Prop :=
  (∑ i, t.X (t.sample ω i)) ≤ d * (1 - δ)

open scoped Classical in
theorem test_bound (t : Test law d h) (hh : 0 < h) (hδ : 0 ≤ δ) :
    (∑ ω, if t.fails δ ω then law ω else 0) ≤ exp (-(d : ℝ) * δ^2 / (4*h)) := by
  classical
  let _ := t.finite
  refine le_trans (le_of_eq ?_) (Seeds.lower t.p t.X t.nonneg t.total t.mean hh hδ t.bounded d)
  rw [← sum_fiberwise univ t.sample]
  refine sum_congr rfl fun a _ => ?_
  rw [← t.marginal a]
  split
  next ha =>
    refine sum_congr rfl fun ω hω => ?_
    simp only [Test.fails, (mem_filter.mp hω).2, ha, ↓reduceIte]
  next ha =>
    refine sum_eq_zero fun ω hω => ?_
    simp only [Test.fails, (mem_filter.mp hω).2, ha, ↓reduceIte]

variable {W : Type} [Fintype W] {J : W → Type} [∀ w, Fintype (J w)]
  (tests : ∀ w, J w → Test law d h)

open scoped Classical in
/-- Count a word at most once, even if several endpoint tests fail. -/
def badWords (δ : ℝ) (ω : Ω) : Finset W :=
  univ.filter fun w => ∃ j, (tests w j).fails δ ω

theorem expected_bad (hp : ∀ ω, 0 ≤ law ω) (hh : 0 < h) (hδ : 0 ≤ δ) :
    (∑ ω, law ω * ((badWords tests δ ω).card : ℝ)) ≤
      (∑ w, (Fintype.card (J w) : ℝ)) * exp (-(d : ℝ) * δ^2 / (4*h)) := by
  classical
  let f := fun ω w j => if (tests w j).fails δ ω then law ω else 0
  have bound (ω) : law ω * ((badWords tests δ ω).card : ℝ) ≤ ∑ w, ∑ j, f ω w j := by
    rw [badWords, natCast_card_filter, mul_sum]
    refine sum_le_sum fun w _ => ?_
    have h0 (j) (_ : j ∈ univ) : 0 ≤ f ω w j := by
      unfold f
      split
      · exact hp _
      · exact le_rfl
    split
    next hw =>
      obtain ⟨j, hj⟩ := hw
      rw [mul_one]
      exact le_trans (by simp [f, hj]) (single_le_sum h0 (mem_univ j))
    next =>
      rw [mul_zero]
      exact sum_nonneg h0
  refine le_trans (sum_le_sum fun ω _ => bound ω) ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [sum_comm]
  exact (sum_le_sum (fun j _ => test_bound (tests w j) hh hδ)).trans
    (by rw [sum_const, nsmul_eq_mul, card_univ])

/-- One table of positive sampling probability achieves the expected bound.
The word tests may be arbitrarily dependent. -/
theorem exists_table (hp : ∀ ω, 0 ≤ law ω) (hn : ∑ ω, law ω = 1)
    (hh : 0 < h) (hδ : 0 ≤ δ) :
    ∃ ω, 0 < law ω ∧ ((badWords tests δ ω).card : ℝ) ≤
      (∑ w, (Fintype.card (J w) : ℝ)) * exp (-(d : ℝ) * δ^2 / (4*h)) := by
  let B := (∑ w, (Fintype.card (J w) : ℝ)) * exp (-(d : ℝ) * δ^2 / (4*h))
  by_contra! halt
  have some : ∃ ω ∈ univ, 0 < law ω :=
    (sum_pos_iff_of_nonneg fun ω _ => hp ω).mp (by rw [hn]; exact zero_lt_one)
  have less : (∑ ω, law ω * B) < ∑ ω, law ω * ((badWords tests δ ω).card : ℝ) := by
    apply sum_lt_sum
    · intro ω _
      rcases (hp ω).eq_or_lt with he | hl
      · simp [← he]
      · exact (mul_lt_mul_of_pos_left (halt ω hl) hl).le
    · obtain ⟨ω, hω, hl⟩ := some
      exact ⟨ω, hω, mul_lt_mul_of_pos_left (halt ω hl) hl⟩
  rw [← sum_mul, hn, one_mul] at less
  exact less.not_ge (expected_bad tests hp hh hδ)

/-! ## Specialization to actual endpoint tests -/

def uniform {S : Type} [Fintype S] (_ : S) : ℝ := 1 / (Fintype.card S : ℝ)

private def endpoint {f r : ℕ} (P : Finset (Fin f) → ℝ) (X : Finset (Fin f))
    (hX : X.card = r) (ht : (∑ Y ∈ rank f r, P Y) = 1)
    (hn : ∀ Y, 0 ≤ P Y) (hb : ∀ Y, Y.card = r → (f.choose r : ℝ) * P Y ≤ h)
    (sample : Ω → Fin d → Equiv.Perm (Fin f)) (hm : Marginal law sample uniform) :
    Test law d h where
  S := Equiv.Perm (Fin f)
  finite := inferInstance
  p := uniform
  X := fun σ => (f.choose r : ℝ) * oriented P X σ
  sample := sample
  nonneg := fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    have hs : (Fintype.card (Equiv.Perm (Fin f)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [show (∑ σ : Equiv.Perm (Fin f), uniform σ) =
      ∑ _ : Equiv.Perm (Fin f), 1 / (Fintype.card (Equiv.Perm (Fin f)) : ℝ) from rfl,
      sum_const, nsmul_eq_mul, card_univ, mul_one_div, div_self hs]
  mean := by
    have hp : (f.choose r : ℝ) ≠ 0 := by
      rw [← card_rank]
      exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨X, mem_rank.mpr hX⟩).ne'
    have hav := orientation_mean P ht X hX
    rw [draw, card_univ] at hav
    unfold uniform
    rw [← mul_sum, ← mul_sum, mul_left_comm, one_div, ← div_eq_inv_mul, hav, mul_one_div, div_self hp]
  bounded := fun σ => ⟨mul_nonneg (Nat.cast_nonneg _) (hn _),
    hb (X.map σ.toEmbedding) ((card_map _).trans hX)⟩
  marginal := hm

/-- A test of the normalized upper endpoint at any fixed free set. -/
def upperTest (b : Block) (H : Finset (Fin b.f)) (hH : H.card = b.k + b.w)
    (hw : (↑(b.w + 1 : ℕ) : ℝ) ≤ h)
    (sample : Ω → Fin d → Equiv.Perm (Fin b.f)) (hm : Marginal law sample uniform) :
    Test law d h :=
  endpoint b.upper H hH b.upper_total b.upper_nonneg
    (fun Y hY => (b.upper_bound Y hY).trans hw) sample hm

/-- A test of the normalized lower endpoint at any fixed free set. -/
def lowerTest (b : Block) (G : Finset (Fin b.f)) (hG : G.card = b.k)
    (hw : (↑(b.w + 1 : ℕ) : ℝ) ≤ h)
    (sample : Ω → Fin d → Equiv.Perm (Fin b.f)) (hm : Marginal law sample uniform) :
    Test law d h :=
  endpoint b.lower G hG b.lower_total b.lower_nonneg
    (fun Y hY => (b.lower_bound Y hY).trans hw) sample hm

/-- Every retained word simultaneously passes all of its tests. -/
theorem passes (ω : Ω) (w : W) (hw : w ∉ badWords tests δ ω) (j : J w) :
    d * (1 - δ) < ∑ i, (tests w j).X ((tests w j).sample ω i) := by
  classical
  exact lt_of_not_ge fun hn => hw (mem_filter.mpr ⟨mem_univ _, j, hn⟩)

#print axioms passes
#print axioms test_bound
#print axioms expected_bad
#print axioms exists_table

end Dasef.Selection
