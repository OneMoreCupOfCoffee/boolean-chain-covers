import SharedSchedule

/-! A nonzero summand uses the markers of the partition's common
schedule, at all indices including the future indices. -/
noncomputable section
namespace Dasef.Shared
open Finset Corner Gross Restriction Words
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (x : Word n r) (t : Fin r → Fin K)
    (l : Fin r → ℕ)
    (hv : ∀ a, Realization.valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l)

def trajectory (c : Setoid (Fin r)) (z : Universe K n c) :=
  markers (index c) (surj c) (Decode.codec r K n) z

def reads (z : Universe K n (part p x)) : Prop :=
  test p x t l hv z = 0 ∨
    ∃ a s, Decode.history p.s.reg x t a s = trajectory (part p x) z ∧
      test p x t l hv z = Decode.sample p.s x t l hv a s

theorem trace (z : Universe K n (part p x)) : reads p x t l hv z := by
  let g := Decode.group p.s.reg x
  let d := view g t n z
  let R := Decode.rest p.s.reg x
  let F := Decode.sample p.s x t l hv
  have he : test p x t l hv z =
      if h : Decode.accepts (classes g) (onto g) t (ids g) R d then
        F (⟨d.2.1,h.1⟩,Pinned.restrict (ids g) ⟨d.2.2.1,h.2.1⟩,d.1.1) d.1.2
      else 0 := Decode.masked_eq (classes g) (onto g) t (ids g) R F d
  split at he
  · rename_i h
    refine Or.inr ⟨(⟨d.2.1,h.1⟩,Pinned.restrict (ids g) ⟨d.2.2.1,h.2.1⟩,d.1.1),d.1.2,?_,he⟩
    exact (matches_history (classes g) (onto g) t (Decode.codec r K n) (ids g)
      (Decode.perm p.s.reg x) (Decode.seed p.s.reg x) (physical g _ z) h).trans
        (same g (Decode.codec r K n) z)
  · exact Or.inl he

#print axioms trace
end Dasef.Shared
