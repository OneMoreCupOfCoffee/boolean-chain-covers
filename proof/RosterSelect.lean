import Roster
import LayerCeiling

/-! One table, all physical words, all bounded offsets and all valid
choices of blocks. Charge each exceptional word once. -/
noncomputable section
namespace Dasef.Roster
open Finset Layout Corner Realization Orient Words
open scoped Classical

variable {r K n w s : ℕ} {A : Type}

def Pass (reg : LayoutMap n r K A) (x : Word n r) (w : ℕ) (δ : ℝ)
    (ω : Entries (Fin n) (Corner.Group K) (Fin r) r s) : Prop :=
  ∀ (a : ListAt reg w x) (fixed : Fin r → Fin s) (i : Index r K),
    let d := target reg x a
    let t := cell reg x a
    let l := offsets reg x a
    let h := ok reg w x a
    1 - δ ≤ ∑ z : Fin s, Selection.uniform z *
      (den d t w l h i * (seeded d t w l h
        (oriented d t w l h (orders d) fixed ω) i z).factor)

theorem choose (reg : LayoutMap n r K A) (w : ℕ) (hs : 0 < s)
    {δ M : ℝ} (hd : 0 ≤ δ)
    (hM : ∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M) :
    ∃ (ω : Entries (Fin n) (Corner.Group K) (Fin r) r s) (E : Finset (Word n r)),
      (E.card : ℝ) ≤
        (((n:ℝ)+1)^(r+1) * ((coefficient r K : ℝ) * (↑(w+1:ℕ):ℝ)^r) *
          Real.exp (-(s : ℝ) * δ^2 / (4*↑(w+1:ℕ)))) * M ∧
      ∀ x, x ∉ E → Pass reg x w δ ω := by
  obtain ⟨ω,E,he,hp⟩ := simultaneous (target reg) (cell reg) w
    (offsets reg) (ok reg w) hs hd
  refine ⟨ω,E,he.trans ?_,hp⟩
  have ht := sum_le_sum (s := univ) fun x _ => Nat.cast_le (α := ℝ) |>.mpr (count reg w x)
  rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_mul,Nat.cast_pow] at ht
  have h := ht.trans (mul_le_mul_of_nonneg_right (LayerCeiling.word_bound hM) (by positivity))
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq (by ring)

#print axioms choose
end Dasef.Roster
