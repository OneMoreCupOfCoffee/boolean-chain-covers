import CentralRound

/-! Price every partition, including one with no retained tile. -/
noncomputable section
namespace Dasef.Joint
open Corner Gross
variable {r K n : ℕ} {T ε δ : ℝ} [NeZero (Stamp.modulus r K n)]

theorem price (p : Prepared r K n T ε) (c : Setoid (Fin r)) (hd : δ < 1)
    (hbalance : p.s.M = (Balance.coefficient r n : ℝ)) :
    0 < p.s.M * Partition.price (buckets K) K c / (1-δ) ∧
    Central.bound r K n (Partition.degree c) δ =
      1 / (p.s.M * Partition.price (buckets K) K c / (1-δ)) := by
  have hk := p.large.hk
  have hb := Speed.bucket_pos p.large
  have hr : r ≤ buckets K := (Nat.le_mul_of_pos_right r hk).trans p.large.hB
  have hf := Nat.descFactorial_pos.mpr ((Partition.degree_le c).trans hr)
  have hm := p.s.pos
  have hs := sub_pos.mpr hd
  rw [Central.bound,Retain.main,← hbalance,Partition.price]
  constructor
  · positivity
  · simp only [div_eq_mul_inv,one_mul,mul_inv,inv_inv,inv_pow]
    ring

#print axioms price
end Dasef.Joint
