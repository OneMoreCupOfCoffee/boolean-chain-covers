import CentralLocal
import CentralOwner

/-! One selection of central cells and a small supplementary cover
work simultaneously, for all sufficiently large K followed by n. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

open Filter
variable [NeZero K] (F : ∀ t, Family p t)

def Priced (δ : ℝ) (b : Tile F) (x : Word n r) : Prop :=
  ∃ l : Fin r → ℕ, (∀ j, l j ≤ Decode.width T K n) ∧
    (∀ j, Fibre.initial (Layers.tally x) j = origin p b.1 j + l j) ∧
    ∃ hv : ∀ a, Realization.valid (Decode.plan p.s.reg x b.1 a) b.1 (Decode.width T K n) l,
      Locked (F b.1) b.2 x l hv ∧
      bound r K n (degree F b) δ ≤ Decode.pay p.s x b.1 l hv

structure Certificate (δ : ℝ) (P : Finset (Equiv.Perm (Fin n))) : Prop where
  width : 0 < length T K n
  balance : p.s.M = (Balance.coefficient r n : ℝ)
  small : (P.card:ℝ) ≤ δ * Balance.coefficient r n
  extra : extendsGrid F P
  distinct : ∀ x b c, member F b x → member F c x → b = c
  single : ∀ b, ∃ π, ∀ x, member F b x → Prefix.covers π x
  representatives : ∃ pick : {b // live F b} ↪ Word n r, ∀ b,
    member F b.val (pick b) ∧ pick b ∉ exceptions p.s
  pays : ∀ b, live F b → ∀ x, member F b x → x ∉ exceptions p.s → Priced F δ b x

theorem assemble {δ : ℝ} (hd : δ ≤ 1) (he : ε ≤ δ) (ht : 3*ε ≤ δ)
    (hl : 0 < length T K n) : ∃ P, Certificate F δ P := by
  obtain ⟨P,hP,hgrid⟩ := supplement F hl
  have hm := Balance.agreement p.s.max p.s.attained
  refine ⟨P,hl,hm,?_,hgrid,fun x _ _ => apart F hl x,Prefix.central F,witness F hl,?_⟩
  · rw [← hm]
    exact hP.trans (mul_le_mul_of_nonneg_right ht p.s.pos.le)
  intro b hb x h hx
  obtain ⟨l,ha,hr,hv,hpay⟩ := retained F hd he hl b hb x h hx
  exact ⟨l,ha,hr,hv,locked (F b.1) b.2 x h l ha hr hv,hpay⟩

theorem eventual {δ : ℝ} (hr : 0 < r) (hT : 0 < T) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ k : NeZero K, ∃ h : NeZero (Stamp.modulus r K n),
        letI := k; letI := h
        ∃ p : Prepared r K n T (δ/3), ∃ F : ∀ t, Family p t, ∃ P, Certificate F δ P := by
  filter_upwards [Gross.prepare hr hT (show 0 < δ/3 by positivity),eventually_gt_atTop 0]
    with K h hk
  filter_upwards [h,Drift.exists_margins hk hT r,eventual_length hk hT] with n h hm hl
  obtain ⟨I,⟨p⟩⟩ := h
  let : NeZero K := ⟨hk.ne'⟩
  let F := fun t => Classical.choice (make p t hm.2)
  exact ⟨inferInstance,I,p,F,assemble F hd (by linarith) (by linarith) (by omega)⟩

#print axioms assemble
#print axioms eventual
end Dasef.Central
