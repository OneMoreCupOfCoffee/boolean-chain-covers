import CornerTail

noncomputable section
namespace Dasef.Corner
open Finset Real Conditional MarkerRate
open scoped Classical

variable {C J : Type} [Fintype C] [DecidableEq C] [Fintype J] {n s : ℕ}

theorem pool_scaled (S : J → Finset (Fin n)) (m : C → ℕ) (x y : J → C)
    (hs : ∀ j, (S j).card = s) (hn : 0 < n) (hm : ∑ c, m c = n)
    (hc : ∀ j, s ≤ m (y j)) (hc' : ∀ j, s + m (x j) ≤ n)
    {t u v : ℝ} (ht : 1 ≤ t) (hu : 0 < u) (hv : 0 < v)
    (hus : (s:ℝ) = u^2) (hvn : (n:ℝ) = v^2) (huv : u ≤ v)
    (hlarge : t^4 ≤ u) (hbig : 8 ≤ u)
    (hmarg : ∀ j, (m (y j) : ℝ) - m (x j) ≤ 2*t^4*v) :
    (∑ w : Row n m, if ∃ j, 4*t^4*u < gap (S j) (x j) (y j) w.1 then (1:ℝ) else 0) ≤
      Fintype.card (Row n m) * (2 * Fintype.card J * exp (-(t^8/56))) := by
  have ht0 : 0 < t := by linarith
  let δ := t^4/u
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := (div_le_one hu).mpr hlarge
  have hds : δ*s = t^4*u := by unfold δ; rw [hus]; field_simp
  have hds2 : δ^2*s = t^8 := by unfold δ; rw [hus]; field_simp
  have h8 : 8 ≤ δ*s := by
    rw [hds]
    exact hbig.trans (le_mul_of_one_le_left hu.le (one_le_pow₀ ht))
  have ho : order s δ ≤ s := by
    have h : (order s δ : ℝ) ≤ δ*s/4 := Nat.floor_le (by positivity)
    have h' : (order s δ : ℝ) ≤ s := by
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) s) hd']
    exact_mod_cast h'
  have hsum (j : J) : (∑ c ∈ ({x j}ᶜ : Finset C), m c) + m (x j) = n := by
    simpa using (sum_compl_add_sum ({x j} : Finset C) m).trans hm
  rw [← hds2]
  refine pool_bound S m x y hs hn hm hd hd' h8 ?_ ?_ ?_
  · intro j
    simpa using ho.trans (hc j)
  · intro j
    have := hsum j
    have := hc' j
    omega
  intro j
  have hsum' : ((∑ c ∈ ({x j}ᶜ : Finset C), m c : ℕ) : ℝ) + m (x j) = n := by
    exact_mod_cast hsum j
  have hpos : 0 < (n : ℝ) := by positivity
  have hb : (s : ℝ)*((m (y j) : ℝ)-m (x j))/n ≤ 2*t^4*u := by
    rw [div_le_iff₀ hpos, hus, hvn]
    calc
      _ ≤ u^2 * (2*t^4*v) := mul_le_mul_of_nonneg_left (hmarg j) (sq_nonneg _)
      _ = 2*t^4*u*v*u := by ring
      _ ≤ 2*t^4*u*v*v := by gcongr
      _ = _ := by ring
  have he : meanCount s n m {y j} + meanCount s n m {x j}ᶜ - s =
      (s:ℝ)*((m (y j) : ℝ)-m (x j))/n := by
    unfold meanCount
    rw [sum_singleton, eq_sub_of_add_eq hsum']
    field_simp
    ring
  rw [he]
  linarith

#print axioms pool_scaled
end Dasef.Corner
