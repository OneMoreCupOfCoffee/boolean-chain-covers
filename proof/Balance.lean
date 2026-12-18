import BalanceShape
import BalanceStep

/-! Identify the layer maximizer and every equivalent realization with
the explicit balanced multinomial. -/
noncomputable section
namespace Dasef.Balance
open Finset Words

variable {r n : ℕ}

theorem value (m : Letter r → ℕ) (htot : ∑ c, m c = n)
    (hmax : ∀ a : Letter r → ℕ, (∑ c, a c = n) →
      (Nat.multinomial univ a : ℝ) ≤ Nat.multinomial univ m) :
    (∀ i j, m i ≤ m j + 1) ∧ Nat.multinomial univ m = coefficient r n := by
  have hb := necessary m htot hmax
  exact ⟨hb,formula m htot hb⟩

theorem agreement {M : ℝ}
    (hM : ∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M)
    (hwitness : ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧ (Nat.multinomial univ m : ℝ) = M) :
    M = (coefficient r n : ℝ) := by
  obtain ⟨m,ht,rfl⟩ := hwitness
  exact congrArg Nat.cast (value m ht hM).2

theorem maximum (r n : ℕ) :
    0 < (coefficient r n : ℝ) ∧
    (∀ m : Letter r → ℕ, (∑ c, m c = n) →
      (Nat.multinomial univ m : ℝ) ≤ coefficient r n) ∧
    ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧
      (Nat.multinomial univ m : ℝ) = coefficient r n := by
  obtain ⟨M,hpos,hM,hw⟩ := LayerCeiling.maximum r n
  rw [← agreement hM hw]
  exact ⟨hpos,hM,hw⟩

theorem equality_iff (m : Letter r → ℕ) (htot : ∑ c, m c = n) :
    Nat.multinomial univ m = coefficient r n ↔ ∀ i j, m i ≤ m j + 1 := by
  refine ⟨fun h => necessary m htot ?_,formula m htot⟩
  rw [h]
  exact (maximum r n).2.1

/-- With enough sites, each part is positive, so successive cumulative
ranks of a maximizing word are distinct and internal. -/
theorem positive_parts (m : Letter r → ℕ) (htot : ∑ c, m c = n)
    (h : Nat.multinomial univ m = coefficient r n) (hn : r+1 ≤ n) :
    ∀ i, 0 < m i := by
  have hq : 0 < n/(r+1) := Nat.div_pos hn (by omega)
  intro i
  have := parts m htot ((equality_iff m htot).mp h) i
  omega

theorem word_bound (r n : ℕ) :
    (Fintype.card (Corner.Word n r) : ℝ) ≤ ((n:ℝ)+1)^(r+1)*coefficient r n :=
  LayerCeiling.word_bound (maximum r n).2.1

#print axioms value
#print axioms agreement
#print axioms maximum
#print axioms equality_iff
#print axioms positive_parts
#print axioms word_bound
end Dasef.Balance
