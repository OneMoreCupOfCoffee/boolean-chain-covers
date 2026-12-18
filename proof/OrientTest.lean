import ActualAverage
import Orient
import Selection

/-! Endpoint tests for the actual product on a target word.
Current seed entries are explicitly fixed, and the remaining entries
independently indexed when evaluating the weighted tile bound. -/

noncomputable section
namespace Dasef.Orient
open Finset Designation Selection Realization Layout Chains BandShift
open scoped Classical

variable {Ω G R A Z : Type} {r K n : ℕ} [Fintype Ω] [Fintype Z]
    (d : Plan Ω (Index r K) G R A r)
    (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ) (h : valid d t w l)
    (U : ∀ i, Z → Fin n → Equiv.Perm (Fin (d.bf i)))
    {law : Z → ℝ} (hm : ∀ i, Marginal law (U i) uniform)
    (fixed : Fin r → Fin n)

def oriented (ω : Z) (i : Index r K) (s : Fin n) :
    SCD (band d t w l h i).cube :=
  (band d t w l h i).physical (U i ω (if i.2 = t i.1 then fixed i.1 else s))

omit [Fintype Z] in
theorem current (ω : Z) (i : Index r K) (hi : i.2 = t i.1) (s : Fin n) :
    den d t w l h i * (seeded d t w l h (oriented d t w l h U fixed ω) i s).factor = 1 := by
  have hpos : ((band d t w l h i).count : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (band d t w l h i).count_pos.ne'
  simp only [den, seeded, blocks, hi, lt_self_iff_false,
    ↓reduceIte]
  exact (mul_one_div _ _).trans (div_self hpos)

private theorem earlier_size (i : Index r K) (hi : i.2 < t i.1) :
    (selected d i).card = (band d t w l h i).k + (band d t w l h i).w := by
  have he := Realization.count d t w l h (fun j => (band d t w l h j).canonical) i
  simp only [hi, offset, hi.ne, ↓reduceIte, add_zero] at he
  exact he

private theorem later_size (i : Index r K) (hi : t i.1 < i.2) :
    (selected d i).card = (band d t w l h i).k := by
  have he := Realization.count d t w l h (fun j => (band d t w l h j).canonical) i
  simp only [not_lt.mpr hi.le, offset, hi.ne', ↓reduceIte, add_zero] at he
  exact he

abbrev Off (t : Fin r → Fin K) := {i : Index r K // i.2 ≠ t i.1}

def test (j : Off t) : Test law n (↑(w+1 : ℕ)) :=
  let i := j.val
  let b := band d t w l h i
  if he : i.2 < t i.1 then
    upperTest (b.block b.canonical (.earlier (selected d i))) (selected d i)
      (earlier_size d t w l h i he) le_rfl (U i) (hm i)
  else
    lowerTest (b.block b.canonical (.later (selected d i))) (selected d i)
      (later_size d t w l h i (lt_of_le_of_ne (le_of_not_gt he) j.property.symm))
      le_rfl (U i) (hm i)

theorem identify (ω : Z) (j : Off t) (s : Fin n) :
    let i := j.val
    let T := test d t w l h U hm j
    den d t w l h i * (seeded d t w l h (oriented d t w l h U fixed ω) i s).factor =
      T.X (T.sample ω s) := by
  dsimp only
  let i := j.val
  let b := band d t w l h i
  have ne := j.property
  rcases lt_or_gt_of_ne ne with he | hl
  · simp only [den, seeded, blocks, oriented, test, he, ne, ↓reduceIte]
    rw [dite_eq_left he, earlier_size d t w l h i he]
    exact congrArg (fun x : ℝ => ((b.f.choose (b.k+b.w) : ℝ) * x))
      (b.physical_upper (U i ω s) (.earlier (selected d i)) (selected d i))
  · simp only [den, seeded, blocks, oriented, test, hl, ne, not_lt.mpr hl.le, ↓reduceIte]
    rw [dite_eq_right (not_lt.mpr hl.le), later_size d t w l h i hl]
    exact congrArg (fun x : ℝ => ((b.f.choose b.k : ℝ) * x))
      (b.physical_lower (U i ω s) (.later (selected d i)) (selected d i))

theorem endpoint (ω : Z) (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ j : Off t, ¬ (test d t w l h U hm j).fails δ ω) (i : Index r K) :
    1 - δ ≤ ∑ s : Fin n, uniform s *
      (den d t w l h i * (seeded d t w l h (oriented d t w l h U fixed ω) i s).factor) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold uniform
  rw [← mul_sum, Fintype.card_fin, one_div, ← div_eq_inv_mul, le_div_iff₀ hn', mul_comm]
  by_cases hi : i.2 = t i.1
  · simp_rw [current d t w l h U fixed ω i hi]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hδ) hn'.le
  · let j : Off t := ⟨i,hi⟩
    have hp' := lt_of_not_ge (hp j)
    refine le_trans hp'.le (le_of_eq (sum_congr rfl fun s _ => ?_))
    exact (identify d t w l h U hm fixed ω j s).symm

#print axioms current
#print axioms identify
#print axioms endpoint
end Dasef.Orient
