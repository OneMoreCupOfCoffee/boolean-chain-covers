import RealFactors
import CornerApplication

/-! A retained skeleton controls precisely the current-product factor
of the physical lower bound. -/
noncomputable section
namespace Dasef.Retain
open Finset Corner Words Layout Realization Chains
open scoped Classical

variable {r K : ℕ} {Ω G R A : Type} [Fintype Ω]

theorem product (d : Plan Ω (Index r K) G R A r)
    (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ) (h : valid d t w l)
    (B : Fin r → Band) (hb : ∀ j, band d t w l h (j,t j) = B j) :
    currentProduct d t w l h = words B (first r) / tiles B := by
  unfold currentProduct
  rw [prod_div_distrib]
  simp only [words,tiles,f,hb,size,rank,first,Bool.false_eq_true,↓reduceIte]

theorem factors (d : Plan Ω (Index r K) G R A r)
    (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ) (h : valid d t w l)
    (B : Fin r → Band) (hb : ∀ j, band d t w l h (j,t j) = B j)
    {θ raw L₀ L : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : 0 ≤ L₀) (hL : 0 ≤ L)
    (hs : ¬ (raw < (1-θ)*L₀/L ∨ (1+θ)*words B (first r) < tiles B)) :
    (1/(1+θ)) * ((1-θ)*L₀/L) ≤ currentProduct d t w l h * raw := by
  rw [product d t w l h B hb]
  have ht : 0 < tiles B := prod_pos (fun j _ => Nat.cast_pos.mpr (B j).count_pos)
  have hw : 0 ≤ words B (first r) :=
    prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hp : 1/(1+θ) ≤ words B (first r)/tiles B := by
    rw [div_le_div_iff₀ (by positivity) ht,one_mul,mul_comm]
    exact le_of_not_gt (fun e => hs (.inr e))
  have hl : (1-θ)*L₀/L ≤ raw := le_of_not_gt (fun e => hs (.inl e))
  exact mul_le_mul hp hl (div_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) h₀) hL)
    (div_nonneg hw ht.le)

#print axioms product
#print axioms factors
end Dasef.Retain
