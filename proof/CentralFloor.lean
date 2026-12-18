import CentralPrice
import Balance

/-! Lower the exact price of a retained word to a common bound
depending on the number of classes and the balanced layer only. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

variable [NeZero K]

def classes (p : Prepared r K n T ε) (x : Word n r) :=
  Fintype.card (Set.range (Decode.group p.s.reg x))

def bound (r K n d : ℕ) (δ : ℝ) :=
  (1-δ) * Retain.main r K (buckets K) d (Balance.coefficient r n)

omit [NeZero K] in
theorem common {δ : ℝ} (hd : δ ≤ 1) (he : ε ≤ δ) (m : Letter r → ℕ)
    (hm : ∑ i, m i = n) (x : Word n r) :
    bound r K n (classes p x) δ ≤ Stamp.keep r K n *
      Retain.main r K (buckets K) (classes p x) (Nat.multinomial univ m) := by
  have hM := Balance.agreement p.s.max p.s.attained
  have hm' := p.s.max m hm
  have hm0 : (0:ℝ) < Nat.multinomial univ m := Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hk : 1 - δ ≤ Stamp.keep r K n := (sub_le_sub_left he 1).trans p.keep.le
  have hk0 := (sub_nonneg.mpr hd).trans hk
  unfold bound Retain.main
  rw [← hM]
  have h := p.s.pos
  refine mul_le_mul hk ?_ (by positivity) hk0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hm0 hm'

theorem uniform {δ : ℝ} (hd : δ ≤ 1) (he : ε ≤ δ) (b : Piece f)
    (x : Word n r) (hl : 0 < length T K n)
    (hx : x ∉ exceptions p.s) (h : contains f b x) (hs : ¬ excluded f b.1) :
    ∃ l : Fin r → ℕ, (∀ j, l j ≤ Decode.width T K n) ∧
      (∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j) ∧
      ∃ hv : ∀ a, Realization.valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l,
        bound r K n (classes p x) δ ≤ Decode.pay p.s x t l hv := by
  obtain ⟨l,ha,hb,hv,hpay⟩ := price f b x hl hx h hs
  exact ⟨l,ha,hb,hv,(common (p:=p) hd he _ (f.c.total (first r)) x).trans hpay⟩

#print axioms common
#print axioms uniform
end Dasef.Central
