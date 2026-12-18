import Balance
import Mathlib.Data.Finset.Lattice.Fold

/-! The denominator for strict flags allows empty endpoint parts.
Only the r−1 internal differences must be nonempty. When n ≥ r+1,
a balanced maximizing profile has all its parts positive. -/
noncomputable section
namespace Dasef.FlagLimit
open Finset Words
open scoped Classical

def profiles (r n : ℕ) : Finset (Letter r → ℕ) :=
  (LayerCeiling.tallies r n).filter fun m => ∀ i, 0 < i.val → i.val < r → 0 < m i

theorem mem_profiles (r n : ℕ) (m : Letter r → ℕ) :
    m ∈ profiles r n ↔ (∑ i, m i) = n ∧ ∀ i, 0 < i.val → i.val < r → 0 < m i := by
  rw [profiles,mem_filter,LayerCeiling.mem_tallies]

def largest (r n : ℕ) : ℕ := (profiles r n).sup (fun m => Nat.multinomial univ m)

theorem largest_eq (r n : ℕ) (hn : r+1 ≤ n) : largest r n = Balance.coefficient r n := by
  obtain ⟨_,hmax,m,ht,he⟩ := Balance.maximum r n
  have hm : Nat.multinomial univ m = Balance.coefficient r n := by exact_mod_cast he
  have hp := Balance.positive_parts m ht hm hn
  unfold largest
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    exact_mod_cast hmax a ((mem_profiles r n a).mp ha).1
  · have hmem : m ∈ profiles r n := (mem_profiles r n m).mpr ⟨ht,fun i _ _ => hp i⟩
    exact hm.ge.trans (Finset.le_sup (f := fun a => Nat.multinomial univ a) hmem)

#print axioms mem_profiles
#print axioms largest_eq
end Dasef.FlagLimit
