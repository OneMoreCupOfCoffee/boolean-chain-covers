import Average
import Mathlib.Tactic.FieldSimp

/-! A one-sided version of equation (1). All marker uncertainties may
depend on the entire orientation tuple and on the chosen schedule. -/
noncomputable section
namespace Dasef.Average
open Finset Designation
variable {Z I S A : Type} [Fintype Z] [Fintype I] [Fintype S] [Fintype A]
  [DecidableEq Z] [DecidableEq I]

/-- Use the rank size for a prescribed endpoint, or the number of
intersecting chains for a current block. One uniform lower test suffices. -/
theorem normalize (p : S → ℝ) (b : S → Block) {f d δ : ℝ}
    (hf : 0 ≤ f) (hd : 0 < d) (hs : ∀ s, (b s).starts = f)
    (htest : 1 - δ ≤ ∑ s, p s * (d * (b s).factor)) :
    (1 - δ) * (f / d) ≤ ∑ s, p s * ((b s).starts * (b s).factor) := by
  refine le_trans (mul_le_mul_of_nonneg_right htest (by positivity : 0 ≤ f/d)) ?_
  rw [sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun s _ => ?_
  rw [hs]
  field_simp

/-- R is the earlier product and L is the current product 1/Λ. In hprod
each future block contributes one, each earlier block a ratio of rank
sizes and each current block a ratio of the start size to the chain count.
The inputs are pointwise test inequalities and algebraic count identities. -/
theorem tile (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (m : A → (I → S) → Z → Marker) (b : A → I → S → Block)
    (Lyr : A → (I → S) → Layer Z I) (w : A → I → S → ℝ) (hw : ∀ a i s, 0 ≤ w a i s)
    {ρ N δ W : ℝ} (hρ : 0 ≤ ρ) (hN0 : 0 < N) (hδ : δ ≤ 1) (hW : 0 ≤ W) (steps : ℕ)
    (ha : ∀ a s, admissible (m a s) (blockAt (b a) s) (Lyr a s))
    (hN : ∀ a s, (initialCount (m a s) (blockAt (b a) s) (Lyr a s) : ℝ) ≤ N)
    (hs : ∀ a s, (∑ z, (m a s z).u) = steps)
    (h : ∀ a s z, ∀ j < (m a s z).u, ρ * (((m a s z).b + (m a s z).u - j : ℕ) : ℝ) ≤
        (((m a s z).a - j : ℕ) : ℝ))
    (f d : A → I → ℝ) (hf : ∀ a i, 0 ≤ f a i) (hd : ∀ a i, 0 < d a i)
    (hstart : ∀ a i s, (b a i s).starts = f a i)
    (htest : ∀ a i, 1 - δ ≤ ∑ x, w a i x * (d a i * (b a i x).factor))
    (L : ℝ) (R : A → ℝ) (hprod : ∀ a, ∏ i, f a i / d a i = L * R a) :
    W * (1 / N) * ρ ^ steps * ((1 - δ)^Fintype.card I * L) * (∑ a, p a * R a) ≤
      W * ∑ a, p a * ∑ s, weight (w a) s *
        probability (m a s) (blockAt (b a) s) (Lyr a s) := by
  apply schedule_bound p hp _ R W _ _ _ hW
  intro a
  have hδ' := sub_nonneg.mpr hδ
  have he := seed_bound (m a) (b a) (Lyr a) (w a) (hw a) hρ hN0 steps
    (ha a) (hN a) (hs a) (h a) (fun i => (1 - δ) * (f a i / d a i))
    (fun i => mul_nonneg hδ' (div_nonneg (hf a i) (hd a i).le))
    (fun i => normalize _ _ (hf a i) (hd a i) (hstart a i) (htest a i))
  rw [prod_mul_distrib, prod_const, card_univ, hprod] at he
  rwa [mul_assoc ((1 - δ)^Fintype.card I)]

#print axioms normalize
#print axioms tile
end Dasef.Average
