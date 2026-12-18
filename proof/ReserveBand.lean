import RealFactors
import CornerReady

/-! Physical rank feasibility for every earlier and later role at once. -/
noncomputable section
namespace Dasef.ReserveBand
open Words Layout Realization Chains Corner Filter Real

variable {r K : ℕ} {T : ℝ} {Ω G R A : Type} [Fintype Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K)
    (w : ℕ) (l : Fin r → ℕ) (B : Fin r → Band)

/-- The current rank is its prescribed offset above a feasible lower endpoint. -/
def Fits : Prop := ∀ j,
  (B j).f = d.bf (j,t j) ∧ (B j).w = w ∧
    tally d (d.block (j,t j)) (left (d.cut (j,t j))) = (B j).k + l j

/-- The reconstructed band is exactly the one prescribed on each current block. -/
theorem agrees (hfit : Fits d t w l B) (h : valid d t w l) (j : Fin r) :
    band d t w l h (j,t j) = B j := by
  obtain ⟨hf,hw,hrank⟩ := hfit j
  unfold band
  conv_rhs => change Band.mk (B j).f (B j).k (B j).w (B j).feasible
  congr 1
  · exact hf.symm
  · rw [selected_tally,hrank]
    simp [prior, BandShift.offset]
  · exact hw.symm

theorem endpoints (hfit : Fits d t w l B)
    (earlier : ∀ i : Index r K, i.2 < t i.1 → w ≤ tally d (d.block i) (left (d.cut i)))
    (later : ∀ i : Index r K, t i.1 < i.2 → w ≤ tally d (d.block i) (right (d.cut i))) :
    valid d t w l := by
  rintro ⟨j,k⟩
  rw [selected_tally]
  rcases lt_trichotomy k (t j) with hk | hk | hk
  · have h := earlier (j,k) hk
    rw [free_letters]
    simp only [prior, BandShift.offset, hk, hk.ne, ↓reduceIte]
    omega
  · subst k
    obtain ⟨hf,hw,hrank⟩ := hfit j
    have h := (B j).feasible
    simp only [prior, BandShift.offset, lt_self_iff_false, ↓reduceIte]
    omega
  · have h := later (j,k) hk
    rw [free_letters]
    simp only [prior, BandShift.offset, not_lt.mpr hk.le, hk.ne', ↓reduceIte]
    omega

theorem paired (hfit : Fits d t w l B) {q : ℕ} (hw : w ≤ q)
    (hpairs : ∀ i : Index r K, i.2 ≠ t i.1 →
      q ≤ tally d (d.block i) (left (d.cut i)) ∧
      q ≤ tally d (d.block i) (right (d.cut i))) :
    valid d t w l :=
  endpoints d t w l B hfit (fun i h => hw.trans (hpairs i h.ne).1)
    (fun i h => hw.trans (hpairs i h.ne').2)

/-- Even the full floored length fits, before subtracting one for the width. -/
theorem grows (hr : 0 < r) (hK : 0 < K) (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, length T K n ≤ blockSize r (buckets K) n / (2*(r+1)) := by
  have hb : 0 < buckets K := by unfold buckets root; positivity
  let a := 2*r*buckets K
  let b := 2*(r+1)
  have ha : (0:ℝ) < a := by unfold a; positivity
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [block_bounds hr hb,
    hs.eventually (eventually_ge_atTop ((a:ℝ)*(2*T*b)))] with n h hn
  change (a:ℝ)*(2*T*b) ≤ √(n:ℝ) at hn
  have h1 : (length T K n : ℝ) ≤ 2*T*√(n:ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ 2*T*√(n:ℝ)/K)).trans
      (div_le_self (by positivity) (by exact_mod_cast hK : (1:ℝ) ≤ K))
  have h2 : (n:ℝ) ≤ a * (blockSize r (buckets K) n:ℝ) := by
    exact_mod_cast (show n ≤ a * blockSize r (buckets K) n from h.1)
  have h3 : (length T K n:ℝ) * b ≤ blockSize r (buckets K) n := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      _ ≤ (a:ℝ) * ((2*T*√(n:ℝ))*b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) ha.le
      _ = ((a:ℝ)*(2*T*b)) * √(n:ℝ) := by ring
      _ ≤ √(n:ℝ) * √(n:ℝ) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (n:ℝ) := Real.mul_self_sqrt (by positivity)
      _ ≤ _ := h2
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(r+1))).mpr
  exact_mod_cast h3

theorem ninety {s x : ℕ} (h : 9/10 * ((s:ℝ)/((r:ℝ)+1)) ≤ x) :
    s / (2*(r+1)) ≤ x := by
  let q := s / (2*(r+1))
  have hq : (q:ℝ) * (2*((r:ℝ)+1)) ≤ s := by
    exact_mod_cast (Nat.div_mul_le_self s (2*(r+1)))
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    _ ≤ ((s:ℝ)/((r:ℝ)+1))/2 := by
      rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_assoc]
      exact hq
    _ ≤ 9/10 * ((s:ℝ)/((r:ℝ)+1)) := by
      linarith [show 0 ≤ (s:ℝ)/((r:ℝ)+1) by positivity]
    _ ≤ _ := h

theorem half_eventually (hr : 0 < r) (hK : 0 < K) (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Plan (Fin n) (Index r K) G R A r)
      (u : Fin r → Fin K) (a : Fin r → ℕ) (b : Fin r → Band),
    Fits p u (length T K n - 1) a b →
    (∀ i : Index r K, i.2 ≠ u i.1 →
      blockSize r (buckets K) n / (2*(r+1)) ≤ tally p (p.block i) (left (p.cut i)) ∧
      blockSize r (buckets K) n / (2*(r+1)) ≤ tally p (p.block i) (right (p.cut i))) →
    valid p u (length T K n - 1) a := by
  filter_upwards [grows hr hK hT] with n hn
  exact fun p u a b hf => paired p u _ a b hf ((Nat.sub_le _ 1).trans hn)

theorem valid_eventually (hr : 0 < r) (hK : 0 < K) (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Plan (Fin n) (Index r K) G R A r)
      (u : Fin r → Fin K) (a : Fin r → ℕ) (b : Fin r → Band),
    Fits p u (length T K n - 1) a b →
    (∀ i : Index r K, i.2 ≠ u i.1 → ∀ c, 9/10 *
      ((blockSize r (buckets K) n:ℝ) / ((r:ℝ)+1)) ≤ tally p (p.block i) c) →
    valid p u (length T K n - 1) a := by
  filter_upwards [half_eventually (G := G) (R := R) (A := A) hr hK hT] with n hn
  intro p u a b hf h
  apply hn p u a b hf
  intro i hi
  exact ⟨ninety (h i hi _),ninety (h i hi _)⟩

#print axioms agrees
#print axioms endpoints
#print axioms paired
#print axioms grows
#print axioms ninety
#print axioms half_eventually
#print axioms valid_eventually
end Dasef.ReserveBand
