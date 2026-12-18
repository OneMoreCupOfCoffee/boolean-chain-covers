import DriftRate
import DriftSafety

/-! Two-sided fibre estimates at the actual marker and seed scales.
The bound is uniform in the physical plan, site equivalence, balanced
residue assignment, hash history and alphabet of the indicated size. -/
noncomputable section
namespace Dasef.Drift
open Finset Filter Topology Layers Words Corner Fibre Layout Realization
open scoped Classical

def allowance (r : ℕ) (C γ D : ℝ) (n : ℕ) :=
  (1 - charge r γ D n) * (1 - cost C D n)^r

theorem allowance_limit (r : ℕ) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (D : ℝ) :
    Tendsto (allowance r C γ D) atTop (𝓝 1) := by
  unfold allowance
  simpa only [sub_zero, one_pow, one_mul] using
    ((charge_limit r hγ D).const_sub 1).mul (((cost_limit hC D).const_sub 1).pow r)

theorem denominator {T D : ℝ} (hT : 0 < T) (hD : 0 < D) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Option (Fin r) → ℕ), (∑ i, s i = n) →
      (∀ j, s (some j) = regionSize n) →
      ∀ m : Letter r → ℕ, (∑ c, m c = n) →
      (∀ j, initial m j = ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊) →
      ∀ {Ω G R A : Type} [Fintype Ω] {K : ℕ} [NeZero K]
        [AddCommGroup A] [DecidableEq A] [Fintype A],
      (Fintype.card A:ℝ) ≤ D * seedCount n →
      ∀ (ρ : ∀ j, Fin (s (some j)) → A), Balanced s ρ →
      ∀ (d : Plan Ω (Index r K) G R A r) (e : Sites s ≃ Ω),
      (∀ x, d.residue (e x) = tag s ρ x) → ∀ (H : Fin r → Fin K → A),
      let M : ℝ := Fintype.card A
      let L : ℝ := Nat.multinomial univ m
      let N : ℝ := (fibre d H (initial m)).card
      let γ := fraction r
      let C := 1/γ
      0 < N ∧ allowance r C γ D n * L / M^r ≤ N ∧ N ≤ overhead r C γ D n * L / M^r := by
  let γ := fraction r
  let C := 1/γ
  have hγ : 0 < γ := fraction_pos r
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [safety hT r, reserve hC hD,
    (cost_limit hC D).eventually (gt_mem_nhds zero_lt_one),
    (charge_limit r hγ D).eventually (gt_mem_nhds zero_lt_one)]
    with n ha hb hc ht s hs he m hm hm' Ω G R A _ K _ _ _ _ hM ρ hρ d e hd H
  let M : ℝ := Fintype.card A
  let L : ℝ := Nat.multinomial univ m
  have h₁ : 1 ≤ M := by
    unfold M
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  have h₂ : 0 < M := by linarith
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.multinomial_pos univ m)
  obtain ⟨hx,hx',hsmall,hbig,hw,hroom⟩ := hb
  obtain ⟨hmx,hux⟩ := hroom M h₂.le hM
  have hc' := hash_bound (C := C) hx h₂.le hmx
  have ht' := tail_bound s he γ hw h₂.le hmx
  have hu : ∀ j, C*(scale n^3*Fintype.card A) ≤ s (some j) := fun j => by rw [he]; exact hux
  obtain ⟨lo,hi⟩ := Fibre.uniform s ρ d e hd m (hm.trans hs.symm) hC _ (ha s hs he m hm hm')
    hx hx' hsmall hbig hu hρ (hc'.trans hc.le) H
  have hq : 0 ≤ tails s γ := by
    unfold tails
    exact sum_nonneg fun _ _ => by positivity
  have hz : tails s γ ≤ charge r γ D n :=
    (le_mul_of_one_le_left hq (one_le_pow₀ h₁)).trans ht'
  have hp : 0 < allowance r C γ D n := mul_pos (sub_pos.mpr ht) (pow_pos (sub_pos.mpr hc) _)
  have hlo : allowance r C γ D n * L / M^r ≤ (fibre d H (initial m)).card := by
    refine le_trans ?_ lo
    unfold allowance
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hL.le
    exact mul_le_mul (sub_le_sub_left hz 1)
      (pow_le_pow_left₀ (sub_nonneg.mpr hc.le) (sub_le_sub_left hc' 1) _)
      (pow_nonneg (sub_nonneg.mpr hc.le) _) (sub_nonneg.mpr (hz.trans ht.le))
  refine ⟨lt_of_lt_of_le (by positivity) hlo,hlo,hi.trans ?_⟩
  unfold overhead
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hL.le
  apply add_le_add _ ht'
  apply pow_le_pow_left₀ _ (add_le_add le_rfl hc')
  exact add_nonneg zero_le_one (add_nonneg hx.le (mul_nonneg h₂.le (by unfold err; positivity)))

#print axioms allowance_limit
#print axioms denominator
end Dasef.Drift
