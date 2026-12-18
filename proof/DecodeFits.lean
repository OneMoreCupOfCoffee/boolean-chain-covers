import Decode
import DecodeHistory
import SafePlans

/-! Match the observed counts to the physical band for every
synchronized schedule, including collisions of the current group IDs. -/
noncomputable section
namespace Dasef.Decode
open Corner Words Layout Realization
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)]
  (reg : LayoutMap n r K (Alphabet r K n)) (x : Word n r) (t : Fin r → Fin K)

theorem observed (a : State reg x t) (j : Fin r) (c : Letter r) :
    tally (plan reg x t a) ((plan reg x t a).block (j,t j)) c =
      Safe.observed reg x (rule reg x j) c := by
  rw [Safe.physical_count,present reg x t a j]
  rfl

theorem fits (l : Fin r → ℕ) (w : ℕ) (B : Fin r → Chains.Band)
    (hf : ∀ j, (B j).f = Safe.observed reg x (rule reg x j) (left j) +
      Safe.observed reg x (rule reg x j) (right j))
    (hk : ∀ j, (B j).k + l j = Safe.observed reg x (rule reg x j) (left j))
    (hw : ∀ j, (B j).w = w) (a : State reg x t) :
    ReserveBand.Fits (plan reg x t a) t w l B := by
  intro j
  have he : (plan reg x t a).cut (j,t j) = j := rfl
  refine ⟨?_,hw j,?_⟩
  · rw [free_letters,observed,observed,he]
    exact hf j
  · rw [observed,he]
    exact (hk j).symm

#print axioms observed
#print axioms fits
end Dasef.Decode
