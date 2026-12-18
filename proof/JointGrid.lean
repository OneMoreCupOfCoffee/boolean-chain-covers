import JointRound
import Nibble

/-! Actual simultaneous permutation covers on the entire rounded grid,
with the exterior allowance reserved. Only the last implication needs
the exterior cover. All limits keep T fixed before K and K before n. -/
noncomputable section
namespace Dasef.Joint
open Finset Filter Corner Gross Central
open scoped Classical Dasef.Partition

variable {r : ℕ} {T γ δ : ℝ}

theorem rounded (hr : 0 < r) (hT : 0 < T) (hδ : 0 < δ) (hd : δ < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ k : NeZero K, ∃ h : NeZero (Stamp.modulus r K n),
        letI := k; letI := h
        ∃ p : Prepared r K n T (δ/3), ∃ F : ∀ t, Family p t, ∃ P,
          Estimate F δ P ∧ ∀ c, CoverAt F δ c := by
  filter_upwards [simultaneous hr hT hδ hd] with K hK
  filter_upwards [hK,thresholds Nibble.rounding r K hδ] with n hn ht
  obtain ⟨k,h,p,F,P,hP,hQ⟩ := hn
  refine ⟨k,h,p,F,P,hP,?_⟩
  intro c
  obtain ⟨κ,he,hrd⟩ := ht c
  exact cover F c (hQ c) he hrd

theorem grid (hr : 0 < r) (hT : 0 < T) (hg : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ k : NeZero K, ∃ h : NeZero (Stamp.modulus r K n),
        letI := k; letI := h
        ∃ p : Prepared r K n T (Partition.allowance γ/3), ∃ A : Perms n,
          (A.card:ℝ) + Partition.allowance γ * Balance.coefficient r n ≤
            (1+γ) * Balance.coefficient r n ∧
          ∀ x, GridWord p x → hits A x := by
  filter_upwards [rounded hr hT (Partition.allowance_pos hg) (Partition.allowance_lt_one γ),
    Partition.budget r hg] with K hK hb
  filter_upwards [hK] with n hn
  obtain ⟨k,h,p,F,P,hP,hc⟩ := hn
  obtain ⟨Q,hQ,hcover⟩ := merge F hc
  obtain ⟨hu,hall⟩ := combine F hP.extra hcover
  refine ⟨k,h,p,P ∪ Q,?_,hall⟩
  have hu' : ((P ∪ Q).card:ℝ) ≤ (P.card:ℝ) + Q.card := by exact_mod_cast hu
  have hs := hP.small
  rw [← hP.balance] at hs ⊢
  linarith only [hu',hs,hQ,hb p.s.M p.s.pos.le]

def Exterior (r : ℕ) (δ : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ [NeZero K] [NeZero (Stamp.modulus r K n)] (p : Prepared r K n T (δ/3)),
      Outside p δ

theorem after_exterior (hr : 0 < r) (hg : 0 < γ)
    (out : Exterior r (Partition.allowance γ)) :
    ∀ᶠ n : ℕ in atTop, Target r n γ := by
  obtain ⟨T,hT,h⟩ := out
  have hc := rounded hr hT (Partition.allowance_pos hg) (Partition.allowance_lt_one γ)
  obtain ⟨K,⟨he,hc⟩,hb⟩ := ((h.and hc).and (Partition.budget r hg)).exists
  filter_upwards [he,hc] with n he hn
  obtain ⟨k,i,p,F,P,hP,hcover⟩ := hn
  exact finish F hP.toCertificate (@he k i p) hcover (hb p.s.M p.s.pos.le)

#print axioms rounded
#print axioms grid
#print axioms after_exterior
end Dasef.Joint
