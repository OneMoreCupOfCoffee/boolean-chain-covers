import JointMark

/-! Two targets are tested against the same order at each physical marker. -/
noncomputable section
namespace Dasef.JointMark
open Finset

abbrev reaches {Z : Type} {f : Z → ℕ} (X A : ∀ z, Finset (Fin (f z)))
    (u v : Z → ℕ) (ω : World f) : Prop :=
  ∀ z, (X z).card + (u z + v z) ≤ f z ∧ state (X z) (ω z) (u z) = A z

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem probability_reaches (f : Z → ℕ) (X A : ∀ z, Finset (Fin (f z))) (u v : Z → ℕ) :
    probability f X A u v =
      ∑ ω : World f, if reaches X A u v ω then mass ω else 0 := rfl

def pair (f : Z → ℕ) (X A B : ∀ z, Finset (Fin (f z))) (u v w t : Z → ℕ) : ℝ :=
  ∑ ω : World f, if reaches X A u v ω ∧ reaches X B w t ω then mass ω else 0

theorem pair_comm (f : Z → ℕ) (X A B : ∀ z, Finset (Fin (f z))) (u v w t : Z → ℕ) :
    pair f X A B u v w t = pair f X B A w t u v := by
  unfold pair
  refine sum_congr rfl fun ω _ => ?_
  simp only [and_comm]

#print axioms probability_reaches
#print axioms pair_comm
end Dasef.JointMark
