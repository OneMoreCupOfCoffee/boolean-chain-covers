import SharedSeen
import CentralAssemble
import CentralOwnerRequest

/-! All retained central targets, with normalized weights over one
schedule space per partition. Subsequent draws remain in the test. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

open Filter
variable [NeZero K] (F : ∀ t, Family p t)

def Local (δ : ℝ) (b : Tile F) (x : Word n r) : Prop :=
  ∃ l : Fin r → ℕ, (∀ j, l j ≤ Decode.width T K n) ∧
    (∀ j, Fibre.initial (Layers.tally x) j = origin p b.1 j + l j) ∧
    ∃ hv : ∀ a, Realization.valid (Decode.plan p.s.reg x b.1 a) b.1 (Decode.width T K n) l,
      Locked (F b.1) b.2 x l hv ∧
      (∀ z, Shared.reads p x b.1 l hv z) ∧
      bound r K n (degree F b) δ ≤
        Shared.average (Shared.part p x) (Shared.test p x b.1 l hv)

structure Estimate (δ : ℝ) (P : Finset (Equiv.Perm (Fin n))) : Prop extends Certificate F δ P where
  mass : ∀ c : Setoid (Fin r), ∑ z, Mix.uniformWeight (Shared.Universe K n c) z = 1
  law : ∀ b, live F b → ∀ x, member F b x → x ∉ exceptions p.s →
    Shared.part p x = Setoid.ker (tuple F b) ∧ Local F δ b x

theorem upgrade {δ : ℝ} {P : Finset (Equiv.Perm (Fin n))} (h : Certificate F δ P) :
    Estimate F δ P := by
  refine ⟨h,Shared.normalized p,?_⟩
  intro b hb x hx he
  obtain ⟨l,hl,hr,hv,ho,hpay⟩ := h.pays b hb x hx he
  refine ⟨congrArg Setoid.ker (actual F b x hx),l,hl,hr,hv,ho,Shared.trace p x b.1 l hv,?_⟩
  exact hpay.trans_eq (Shared.physical_price p x b.1 l hv)

theorem central {δ : ℝ} (hr : 0 < r) (hT : 0 < T) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ k : NeZero K, ∃ h : NeZero (Stamp.modulus r K n),
        letI := k; letI := h
        ∃ p : Prepared r K n T (δ/3), ∃ F : ∀ t, Family p t, ∃ P, Estimate F δ P := by
  filter_upwards [eventual hr hT hδ hd] with K hK
  filter_upwards [hK] with n hn
  obtain ⟨k,h,p,F,P,hP⟩ := hn
  exact ⟨k,h,p,F,P,upgrade F hP⟩

#print axioms upgrade
#print axioms central
end Dasef.Central
