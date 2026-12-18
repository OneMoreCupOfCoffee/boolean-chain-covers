import CornerMargins
import CornerSizes
import CornerDecay

/-! Simultaneous numeric input for every corner at every cell. -/
noncomputable section
namespace Dasef.Corner
open Filter Real Words Fibre Finset

def buckets (K : ℕ) := ⌈root K^20⌉₊
def length (T : ℝ) (K n : ℕ) := ⌊2*T*√(n:ℝ)/K⌋₊

structure Ready (r K n : ℕ) (T : ℝ) : Prop where
  hk : 0 < K
  hn : 0 < n
  ht : 1 ≤ root K
  main : n ≤ 2 * r * buckets K * blockSize r (buckets K) n
  small : 2*((r:ℝ)+1)*blockSize r (buckets K) n ≤ n
  grows : 8 ≤ √(blockSize r (buckets K) n:ℝ)
  gap : root K^4 ≤ √(blockSize r (buckets K) n:ℝ)
  rootLarge : 2*(T+1) ≤ root K^4
  slack : 4*(T+1)*((r:ℝ)+1) ≤ √(n:ℝ)
  narrow : 2*r*(16*((r:ℝ)+1))*(4*r*T)*(4+2*(4*r*T)) ≤ root K

theorem ready {r : ℕ} (hr : 0 < r) (T : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Ready r K n T := by
  have ht := root_limit
  have hz := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp ht
  have hb : Tendsto buckets atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp ht).eventually
      (eventually_ge_atTop (b:ℝ))] with K h
    exact Nat.cast_le (α := ℝ) |>.mp (le_trans h (Nat.le_ceil _))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 1),
      hb.eventually (eventually_ge_atTop (2*(r+1))),
      hz.eventually (eventually_ge_atTop (2*(T+1))),
      ht.eventually (eventually_ge_atTop (2*r*(16*((r:ℝ)+1))*(4*r*T)*(4+2*(4*r*T))))]
    with K hk h1 hB hz' ht'
  have hB' : 0 < buckets K := by omega
  have hs := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := hs.comp (block_tendsto hr hB')
  filter_upwards [eventually_gt_atTop (0:ℕ),block_bounds hr hB',
    hg.eventually (eventually_ge_atTop 8),hg.eventually (eventually_ge_atTop (root K^4)),
    hs.eventually (eventually_ge_atTop (4*(T+1)*((r:ℝ)+1)))]
    with n hn h h8 h4 hs'
  refine ⟨hk,hn,h1,h.1,?_,h8,h4,hz',hs',ht'⟩
  have hbr : 2*(r+1) ≤ r * buckets K := hB.trans (Nat.le_mul_of_pos_left _ hr)
  have hlu := Nat.mul_le_mul_right (blockSize r (buckets K) n) hbr
  have hb'' := (Nat.le_div_iff_mul_le (Nat.mul_pos hr hB')).mp h.2
  rw [mul_comm] at hb''
  exact_mod_cast hlu.trans hb''

variable {r K n : ℕ} {T : ℝ}

theorem central (hr : 1 ≤ r) (hT : 0 ≤ T) (H : Ready r K n T)
    (m : Letter r → ℕ) (hm : ∑ c, m c = n)
    (i : Fin r → Fin K) (a : Fin r → ℕ) (ha : ∀ j, a j ≤ length T K n)
    (h : ∀ j, initial m j =
      ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ + (i j).val*length T K n + a j) :
    let s := blockSize r (buckets K) n
    (∀ x, s ≤ m x ∧ s + m x ≤ n) ∧
      ∀ x y, (m y:ℝ) - m x ≤ 2*root K^4*√(n:ℝ) := by
  intro s
  let v := √(n:ℝ)
  let q := (r:ℝ)+1
  have hn : v^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hq : 2 ≤ q := by unfold q; linarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  have hq0 : 0 < q := by linarith
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hs : 2*q*(s:ℝ) ≤ n := H.small
  have hsl : 4*(T+1)*q ≤ v := H.slack
  have hv : 1 ≤ v := by nlinarith
  have hw : 4*(T+1)*v ≤ (n:ℝ)/q := by
    rw [le_div_iff₀ hq0]; nlinarith [mul_le_mul_of_nonneg_right hsl hv0]
  have hx : T*v ≤ (n:ℝ)/q := by nlinarith
  have hma := margins m hm H.hk hT hv i a ha hx h
  have h' (c : Letter r) := abs_le.mp (hma c)
  change ∀ c, -(2*(T+1)*v) ≤ (m c:ℝ) - (n:ℝ)/q ∧
      (m c:ℝ) - (n:ℝ)/q ≤ 2*(T+1)*v at h'
  constructor
  · intro x
    have ha' : 2*(s:ℝ) ≤ (n:ℝ)/q := (le_div_iff₀ hq0).mpr (by linarith)
    have hn' : 2*((n:ℝ)/q) ≤ n := by
      rw [← mul_div_assoc, div_le_iff₀ hq0]
      nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n)]
    have h1 : (s:ℝ) ≤ m x := by linarith [h' x]
    have h2 : (s:ℝ) + m x ≤ n := by linarith [h' x]
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · intro x y
    change _ ≤ 2*root K^4*v
    linarith [h' x,h' y,mul_le_mul_of_nonneg_right H.rootLarge hv0]

#print axioms ready
#print axioms central
end Dasef.Corner
