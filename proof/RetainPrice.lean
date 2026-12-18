import MixSchedule
import CornerGrid

/-! Scalar conversion of the physical estimate to the scale in (2).
The marker alphabet and lower layer cancel exactly. -/
noncomputable section
namespace Dasef.Retain
open Filter Topology

def main (r K B d : ℕ) (L : ℝ) :=
  (1/(K:ℝ))^(r-d) * (1 / (B.descFactorial d:ℝ) * ((B:ℝ)^r / L))

def discount (r K : ℕ) (κ ρ δ : ℝ) := ρ^(r*K) * (1-δ)^(r*K) / κ

theorem cancel (r K B d : ℕ) {M κ L₀ L : ℝ} (hM : 0 < M)
    (hκ : 0 < κ) (h₀ : 0 < L₀) (hL : 0 < L) (ρ δ θ : ℝ) :
    ((1/(K:ℝ))^(r-d) * (1 / (B.descFactorial d:ℝ) * ((B:ℝ)/M)^r)) *
      (1 / (κ*L₀/M^r)) * ρ^(r*K) * (1-δ)^(r*K) *
        (1/(1+θ) * ((1-θ)*L₀/L)) =
    discount r K κ ρ δ * ((1-θ)/(1+θ)) * main r K B d L := by
  unfold discount main
  rw [div_pow (B:ℝ) M]
  have hs : 1 / (κ*L₀/M^r) = M^r / (κ*L₀) := by rw [one_div,inv_div]
  rw [hs]
  field_simp

theorem tends (r K : ℕ) {κ ρ δ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) (hρ : Tendsto ρ atTop (𝓝 1))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => discount r K (κ n) (ρ n) (δ n)) atTop (𝓝 1) := by
  simpa only [discount, sub_zero, one_pow, one_mul, div_one] using!
    ((hρ.pow (r*K)).mul ((hδ.const_sub 1).pow (r*K))).div hκ one_ne_zero

theorem theta_limit :
    Tendsto (fun K => (1-Corner.theta K)/(1+Corner.theta K)) atTop (𝓝 1) := by
  have h : Tendsto Corner.theta atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Corner.root_limit
  simpa only [sub_zero,add_zero,div_one] using!
    (h.const_sub 1).div (h.const_add 1) (by norm_num)

#print axioms cancel
#print axioms tends
#print axioms theta_limit
end Dasef.Retain
