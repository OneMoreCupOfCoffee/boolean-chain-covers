import DriftRanks
import DriftUnits
import DriftSize

/-! The numerator of the supported likelihood uses the post-main-move
multinomial. After the one-unit corrections it is uniformly at least
1 − θ/2 times the lower corner size. -/
noncomputable section
namespace Dasef.Drift
open Finset Words Corner Real Filter

variable {r K : ℕ} {T : ℝ}

theorem window (t : Fin r → Fin K) (m start : Letter r → ℕ)
    (h : ℕ) (hh : 1 ≤ h)
    (htot : ∑ c, m c = ∑ c, start c)
    (hr : ∀ j, Fibre.initial m j = Fibre.initial start j + (t j).val * h)
    {μ v ε : ℝ} (ht : 0 ≤ T) (hv : 1 ≤ v)
    (ha : ∀ c, |(start c : ℝ) - μ| ≤ 2*(T+1)*v)
    (hlo : radius r K T * v ≤ μ) (he : 0 < ε)
    (hgap : ↑(r*K : ℕ) * (2*(radius r K T*v)+1) ≤ ε*μ) :
    ∃ post : Letter r → ℕ, (∀ j, (m j : ℤ) + Mix.total t (h-1) j = post j) ∧
      1 - ε ≤ (Nat.multinomial univ post : ℝ) / Nat.multinomial univ start := by
  let W := radius r K T * v
  have hv' : 0 < v := by linarith
  have hW : 0 ≤ W := by unfold W radius; positivity
  have hμ : 0 ≤ μ := hW.trans hlo
  have hN : (steps t : ℝ) ≤ ↑(r*K : ℕ) := Nat.cast_le.mpr (length_le t)
  have hd : (steps t : ℝ) + 2*(T+1)*v ≤ W := by
    unfold W radius
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (r*K)) hv]
  have hs (c : Letter r) : steps t ≤ start c := by
    have hc := (abs_le.mp (ha c)).1
    have hl : (steps t : ℝ) ≤ start c := by linarith [hd.trans hlo]
    exact_mod_cast hl
  have hwin (k : ℕ) (_hk : k < steps t) (c : Letter r) :
      μ-W ≤ (path t start k c : ℝ) ∧ (path t start k c : ℝ) ≤ μ+W := by
    have h1 := path_cast t start hs k c
    have h2 := abs_le.mp (used_bound t k c)
    have h3 : (start c : ℝ) ≤ (path t start k c : ℝ) + steps t :=
      by exact_mod_cast (show start c ≤ path t start k c + steps t by omega)
    have h4 : (path t start k c : ℝ) ≤ (start c : ℝ) + steps t :=
      by exact_mod_cast (show path t start k c ≤ start c + steps t by omega)
    constructor <;> linarith [abs_le.mp (ha c)]
  have hb : (steps t : ℝ) * ((μ+W)+1-(μ-W)) ≤ ε*((μ+W)+1) := by
    calc
      _ = (steps t : ℝ) * (2*W+1) := by ring
      _ ≤ ↑(r*K : ℕ) * (2*W+1) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ ε*μ := hgap
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he.le
  refine ⟨path t start (steps t),?_,?_⟩
  · intro c
    rw [path_cast t start hs, used_all]
    exact drift t m start h hh htot hr c
  · have hres := Ratios.residual (path t start) (steps t)
      (sub_nonneg.mpr hlo) (add_nonneg hμ hW) (by change μ-W ≤ μ+W+1; linarith)
      (unit_steps t start hs) hwin hb
    rw [path_zero] at hres
    exact hres

theorem correction (hK : 0 < K) (hT : 0 < T) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : Fin r → Fin K) (m start : Letter r → ℕ),
      (∑ c, m c = n) → (∑ c, start c = n) →
      (∀ j, Fibre.initial m j =
        ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ + (t j).val * Corner.length T K n) →
      (∀ j, Fibre.initial start j = ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊) →
      ∃ post : Letter r → ℕ,
        (∀ j, (m j : ℤ) + Mix.total t (Corner.length T K n - 1) j = post j) ∧
        1 - theta K / 2 ≤ (Nat.multinomial univ post : ℝ) / Nat.multinomial univ start := by
  filter_upwards [space hK hT (positive hK) r] with n hn
  obtain ⟨hv,hh,hd,hgap⟩ := hn
  intro t m start hm hs hm' hs'
  have hx : T*√(n:ℝ) ≤ (n:ℝ)/(r+1) := by
    exact (mul_le_mul_of_nonneg_right (show T ≤ radius r K T by
      unfold radius; linarith [Nat.cast_nonneg (α := ℝ) (r*K)]) (sqrt_nonneg _)).trans hd
  have ha := margins start hs hK hT.le hv (fun _ => (⟨0,hK⟩ : Fin K)) (fun _ => 0)
    (fun _ => Nat.zero_le _) hx (fun j => by simpa using hs' j)
  exact window t m start _ hh (hm.trans hs.symm) (fun j => by rw [hm',hs'])
    hT.le hv ha hd (positive hK) hgap

#print axioms window
#print axioms correction
end Dasef.Drift
