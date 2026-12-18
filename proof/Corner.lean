import ChainBand
import MarkerRate

/-! Count a whole skeleton at a corner selected by the band counts.
The corner need not belong to each individual tile. -/
noncomputable section
namespace Dasef.Corner
open Finset Chains

def high (b : Band) : Bool := decide (b.pivot = b.k + b.w)
def rank (b : Band) (c : Bool) : ℕ := if c then b.k + b.w else b.k
def size (b : Band) (c : Bool) : ℝ := b.f.choose (rank b c)

/-- Imbalance in the direction that can increase the chain count.
The larger letter outnumbers the smaller one by at most D. -/
def balanced (b : Band) (c : Bool) (D : ℝ) : Prop :=
  (b.f : ℝ) - 2 * rank b c ≤ D

def narrow (b : Band) (D γ : ℝ) : Prop :=
  (b.w : ℝ) * (D + 2*b.w) ≤ γ * (b.k + 1)

/-- A telescoping bound on the increase from rank k to rank t. -/
theorem growth (b : Band) {E : ℝ} (he : 0 ≤ E)
    (hf : (b.f : ℝ) - 2*b.k ≤ E) (t : ℕ) (hl : b.k ≤ t) (hu : t ≤ b.k+b.w) :
    ((b.f.choose t : ℝ) - b.f.choose b.k) * (b.k + 1 : ℝ) ≤
      ((t : ℝ) - b.k) * E * b.count := by
  induction t, hl using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hi' : i ≤ b.k+b.w := by omega
    have hfi := hi'.trans b.feasible
    have hrec := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq b.f i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hfi] at hrec
    have hc : (b.f.choose i : ℝ) ≤ b.count := by exact_mod_cast b.maximum.2 i hi hi'
    have hik : (b.k : ℝ) ≤ i := by exact_mod_cast hi
    have hdiff : ((b.f.choose (i+1) : ℝ) - b.f.choose i) * (b.k+1 : ℝ) ≤ E * b.count := by
      rcases le_total (b.f.choose (i+1) : ℝ) (b.f.choose i) with h|h
      · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)).trans
          (by positivity)
      calc
        _ ≤ ((b.f.choose (i+1) : ℝ) - b.f.choose i) * (i+1 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr h)
        _ = ((b.f : ℝ) - 2*i - 1) * b.f.choose i := by linarith
        _ ≤ E * b.f.choose i := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ E * b.count := mul_le_mul_of_nonneg_left hc he
    rw [Nat.cast_succ]
    linarith [ih hi']

theorem from_low (b : Band) {D γ : ℝ} (hD : 0 ≤ D) (hs : narrow b D γ)
    (hc : balanced b (high b) D) :
    (1-γ) * (b.count : ℝ) ≤ size b false := by
  have hr : rank b (high b) ≤ b.k+b.w := by unfold rank; split <;> omega
  have hr' : (rank b (high b) : ℝ) ≤ b.k + (b.w : ℝ) := by exact_mod_cast hr
  unfold balanced at hc
  have he : 0 ≤ D + 2*(b.w : ℝ) := by positivity
  have hp : (b.pivot : ℝ) ≤ b.k + (b.w : ℝ) := by exact_mod_cast b.pivot_band.2
  have hg := growth b he (by linarith) b.pivot b.pivot_band.1 b.pivot_band.2
  change ((b.count : ℝ) - b.f.choose b.k) * _ ≤ _ at hg
  have ht := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (b.pivot : ℝ) - b.k ≤ b.w by linarith) he)
    (Nat.cast_nonneg (α := ℝ) b.count)).trans
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) b.count))
  change _ ≤ (b.f.choose b.k : ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < (b.k : ℝ)+1 by positivity)
  linarith [hg.trans ht]

/-- Either the top corner counts every piece exactly or the low
corner is close to the pivot, even if many individual pieces miss it. -/
theorem from_corner (b : Band) {D γ : ℝ} (hD : 0 ≤ D) (hγ : 0 ≤ γ)
    (hs : narrow b D γ) :
    (1-γ) * (b.count : ℝ) ≤ size b (high b) := by
  by_cases h : b.pivot = b.k+b.w
  · have he : size b (high b) = (b.count : ℝ) := by simp [size, rank, high, Band.count, h]
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hh : high b = false := by simp [high, h]
  have hf : b.f ≤ 2*(b.k+b.w) := by unfold Band.pivot at h; omega
  have hf' : (b.f : ℝ) ≤ 2*((b.k : ℝ)+b.w) := by exact_mod_cast hf
  have hs' : narrow b 0 γ :=
    (mul_le_mul_of_nonneg_left (show (0:ℝ) + 2*b.w ≤ D + 2*b.w by linarith) (Nat.cast_nonneg _)).trans hs
  have hbal : (b.f : ℝ) - 2*b.k ≤ 0 + 2*b.w := by linarith
  have hg := growth b (show 0 ≤ 0+2*(b.w:ℝ) by positivity) hbal
    b.pivot b.pivot_band.1 b.pivot_band.2
  change ((b.count : ℝ) - b.f.choose b.k) * _ ≤ _ at hg
  have hp : (b.pivot : ℝ) ≤ b.k + (b.w : ℝ) := by exact_mod_cast b.pivot_band.2
  have ht := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (b.pivot : ℝ) - b.k ≤ b.w by linarith)
      (show 0 ≤ 0+2*(b.w:ℝ) by positivity))
    (Nat.cast_nonneg (α := ℝ) b.count)).trans
    (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) b.count))
  rw [hh]
  change _ ≤ (b.f.choose b.k : ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < (b.k : ℝ)+1 by positivity)
  linarith [hg.trans ht]

#print axioms growth
#print axioms from_low
#print axioms from_corner
end Dasef.Corner
