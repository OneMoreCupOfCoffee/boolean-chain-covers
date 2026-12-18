import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Powerset

/- Read this file in isolation. The question uses no definitions or imports
from the proposed solution. The underlying ground set is Fin n. -/
open Filter
open scoped Topology

namespace Review

noncomputable def coverSize (r n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ family : Finset (Finset (Finset (Fin n))),
    (∀ chain ∈ family, ∀ A ∈ chain, ∀ B ∈ chain, A ⊆ B ∨ B ⊆ A) ∧
    (∀ flag : Fin r → Finset (Fin n), StrictMono flag →
      ∃ chain ∈ family, ∀ j, flag j ∈ chain) ∧ family.card = k}

noncomputable def largestLayer (r n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ gaps : Fin (r + 1) → ℕ,
    (∑ j, gaps j) = n ∧
    (∀ j, 0 < j.val → j.val < r → 0 < gaps j) ∧
    Nat.multinomial Finset.univ gaps = k}

def question : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun n : ℕ => (coverSize r n : ℝ) / (largestLayer r n : ℝ)) atTop (𝓝 1)

end Review
