import EnvelopeRate
import CornerApplication

/-! Quantifiers for the earlier likelihood estimate. -/
noncomputable section
namespace Dasef.Envelope
open Finset Corner Words Real
open scoped Classical
variable {r K n : ℕ} {Z : Type}

def threshold (K : ℕ) (start marg : Letter r → ℕ) : ℝ :=
  (1-theta K) * Nat.multinomial univ start / (Nat.multinomial univ marg : ℝ)

def count (reg : LayoutMap n r K Z) (t : Fin r → Fin K)
    (w : ℕ) (g : Fin r → Corner.Group K) (marg start : Letter r → ℕ) :=
  ∑ x : Conditional.Row n marg,
    if likelihood reg t w g x.1 < threshold K start marg then (1:ℝ) else 0

def baseAt (T : ℝ) (n : ℕ) (start : Letter r → ℕ) : Prop :=
  (∑ j, start j = n) ∧ ∀ j, Fibre.initial start j =
    ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊

def Uniform (r K n : ℕ) (T p : ℝ) : Prop :=
  ∀ {Z : Type} (reg : LayoutMap n r K Z),
    (∀ j, (pool reg j).card = blockSize r (buckets K) n) →
    ∀ (t : Fin r → Fin K) (g : Fin r → Corner.Group K) (marg start : Letter r → ℕ),
    (∑ j, marg j = n) → Buffer.ranksAt T n t marg → baseAt T n start →
    count reg t (length T K n - 1) g marg start ≤ (Nat.multinomial univ marg:ℝ) * p

theorem probability {T p : ℝ} (hu : Uniform r K n T p)
    (reg : LayoutMap n r K Z) (hs : ∀ j, (pool reg j).card = blockSize r (buckets K) n)
    (t : Fin r → Fin K) (g : Fin r → Corner.Group K) (marg start : Letter r → ℕ)
    (hm : ∑ j, marg j = n) (ht : Buffer.ranksAt T n t marg) (hb : baseAt T n start) :
    count reg t (length T K n - 1) g marg start /
      (Fintype.card (Conditional.Row n marg) : ℝ) ≤ p := by
  rw [layer_size _ hm, div_le_iff₀ (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)), mul_comm p]
  exact hu reg hs t g marg start hm ht hb

#print axioms probability
end Dasef.Envelope
