import CentralCell

/-! Restrict a single rank coordinate to one of its two distant tails.
The interval is constructed at a representative, then recovered
from the common base of the entire frame. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

abbrev Side (r : ℕ) := Fin r × Bool

def center (n : ℕ) (j : Fin r) := (j.val+1:ℝ)*((n:ℝ)/(r+1))

def far (n : ℕ) (U : ℝ) (a : Side r) (j : Fin r) (k : ℕ) : Prop :=
  j = a.1 → if a.2 then center n j + (U+1) * Real.sqrt n < k
    else (k:ℝ) + (U+1) * Real.sqrt n < center n j

abbrev rank (x : Word n r) (j : Fin r) := Fibre.initial (Layers.tally x) j

theorem between (a : Side r) (j : Fin r) {k b c : ℕ} (hb : b ≤ k) (hc : k ≤ c)
    (hl : far n U a j b) (hu : far n U a j c) : far n U a j k := by
  intro he
  specialize hl he
  specialize hu he
  cases ha : a.2 <;> simp [ha] at hl hu ⊢
  · exact lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr hc) le_rfl) hu
  · exact hl.trans_le (Nat.cast_le.mpr hb)

theorem clip (a : Side r) (j : Fin r) (base f z : ℕ) (hz : z ≤ f)
    (hok : far n U a j (base+z)) :
    ∃ b : Band, b.f = f ∧ ∀ k ≤ b.f,
      (b.k ≤ k ∧ k ≤ b.k+b.w) ↔ far n U a j (base+k) := by
  let A := (range (f+1)).filter fun k => far n U a j (base+k)
  have hn : A.Nonempty := ⟨z,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),hok⟩⟩
  have h₁ := mem_filter.mp (min'_mem A hn)
  have h₂ := mem_filter.mp (max'_mem A hn)
  have hu := Nat.le_of_lt_succ (mem_range.mp h₂.1)
  have hl := min'_le A _ (max'_mem A hn)
  have he := Nat.add_sub_of_le hl
  refine ⟨⟨f,A.min' hn,A.max' hn - A.min' hn,by omega⟩,rfl,?_⟩
  intro k hk
  change k ≤ f at hk
  change (A.min' hn ≤ k ∧ k ≤ A.min' hn + (A.max' hn - A.min' hn)) ↔ _
  rw [he]
  constructor
  · rintro ⟨ha,hb⟩
    exact between a j (Nat.add_le_add_left ha _) (Nat.add_le_add_left hb _) h₁.2 h₂.2
  · intro h
    have hm : k ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),h⟩
    exact ⟨min'_le A _ hm,le_max' A _ hm⟩

#print axioms between
#print axioms clip
end Dasef.Outer
