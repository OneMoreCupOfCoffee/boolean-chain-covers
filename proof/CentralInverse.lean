import CentralLocal
import Partition

/-! The common marginal price and the cost coefficient in the rounding
obligation are reciprocals after accounting for the retained fraction. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

variable (F : ∀ t, Family p t) (b : Tile F)

theorem denominators :
    0 < (buckets K).descFactorial (degree F b) ∧ 0 < buckets K ∧ 0 < K := by
  have h := Fintype.card_le_of_surjective _ (Corner.onto (tuple F b))
  rw [Fintype.card_fin] at h
  have hB := p.large.hhalf
  exact ⟨Nat.descFactorial_pos.mpr (h.trans (by omega)),Speed.bucket_pos p.large,p.large.hk⟩

theorem reciprocal {δ : ℝ} (hδ : δ < 1) :
    0 < bound r K n (degree F b) δ ∧
    (bound r K n (degree F b) δ)⁻¹ =
      p.s.M * Partition.price (buckets K) K (Setoid.ker (tuple F b)) / (1-δ) := by
  obtain ⟨hd,hB,hK⟩ := denominators F b
  have hm := p.s.pos
  have hs := sub_pos.mpr hδ
  rw [bound,Retain.main,← Balance.agreement p.s.max p.s.attained,Partition.tuple_price]
  constructor
  · positivity
  · simp only [div_eq_mul_inv,one_mul,mul_inv,inv_inv,inv_pow]
    unfold degree
    ring

#print axioms denominators
#print axioms reciprocal
end Dasef.Central
