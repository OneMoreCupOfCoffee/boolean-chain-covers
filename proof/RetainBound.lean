import Retain
import RetainPrice

/-! Explicit retained lower bound, conditional on the physical
averaging hypotheses in Mix.bound and the band identification. -/
noncomputable section
namespace Dasef.Retain
open Finset Corner Words Layout Realization Chains
open scoped Classical

variable {r K : ℕ} {Ω G R A : Type} [Fintype Ω] [Fintype G] [Nonempty G]

theorem retained (C S : Type) [Fintype C] [Fintype S] [Nonempty S]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K)
    (w : ℕ) (l : Fin r → ℕ) (h : valid d t w l)
    (B : Fin r → Band) (hb : ∀ j, band d t w l h (j,t j) = B j)
    {θ raw L₀ L κ ρ δ P : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : 0 < L₀) (hL : 0 < L)
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : δ ≤ 1)
    (hs : ¬ (raw < (1-θ)*L₀/L ∨ (1+θ)*words B (first r) < tiles B))
    (hpay : let M := Fintype.card G * r.factorial * Fintype.card S
            Mix.price C G (Equiv.Perm (Fin r) × S) r K *
              (1 / (κ * L₀ / (M:ℝ)^r)) * ρ^(∑ j, (t j).val) *
              ((1-δ)^Fintype.card (Index r K) * currentProduct d t w l h) * raw ≤ P) :
    discount r K κ ρ δ * ((1-θ)/(1+θ)) * main r K (Fintype.card G) (Fintype.card C) L ≤ P := by
  let M := Fintype.card G * r.factorial * Fintype.card S
  have hm : 0 < (M:ℝ) := by unfold M; positivity
  have hp := factors d t w l h B hb hθ hθ1 h₀.le hL.le hs
  have hu : ∑ j, (t j).val ≤ r*K := by
    calc
      _ ≤ ∑ _ : Fin r, K := sum_le_sum fun j _ => (t j).isLt.le
      _ = _ := by simp
  have hi : Fintype.card (Index r K) = r*K := by simp [Index]
  have he := pow_le_pow_of_le_one hρ hρ1 hu
  have ha : 0 ≤ (1-δ) := sub_nonneg.mpr hδ
  have hfac : 0 ≤ 1/(1+θ)*((1-θ)*L₀/L) :=
    mul_nonneg (by positivity) (div_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) h₀.le) hL.le)
  rw [← cancel r K (Fintype.card G) (Fintype.card C) hm hκ h₀ hL ρ δ θ]
  dsimp only at hpay
  have e := Mix.marker_price C G S r K
  dsimp only at e
  rw [e, hi, ← mul_assoc _ ((1-δ)^(r*K)), mul_assoc _ (currentProduct _ _ _ _ _)] at hpay
  refine le_trans ?_ hpay
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)) hp hfac (by positivity)

#print axioms retained
end Dasef.Retain
