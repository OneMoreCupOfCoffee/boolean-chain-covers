import Safe
import SafeWidth

/-! Build a band at any physical pool and any observed offset.
The word is the observed one, before any choices of new letters. -/
noncomputable section
namespace Dasef.Safe
open Corner Words Chains Drift Finset Filter
open scoped Classical

variable {r n K : ℕ} {A : Type} {T : ℝ}

structure Ready (r K n : ℕ) (T : ℝ) : Prop where
  scale_ok : 10*((r:ℝ)+1) ≤ scale n
  width : ((length T K n - 1 : ℕ):ℝ) ≤ ((blockSize r (buckets K) n:ℝ) / ((r:ℝ)+1)) / 4

theorem ready (hr : 0 < r) (hk : 0 < K) (ht : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, Ready r K n T := by
  filter_upwards [scale_limit.eventually (eventually_ge_atTop (10*((r:ℝ)+1))),
      quarter_width hr hk ht] with n hx hw
  exact ⟨hx,hw⟩

def observed (reg : LayoutMap n r K A) (x : Word n r) (j : Query r K) (c : Letter r) :=
  ((pool reg j).filter fun k => x k = c).card

theorem all_letters (H : Ready r K n T) (reg : LayoutMap n r K A)
    (x : Word n r) (j : Query r K)
    (hs : (pool reg j).card = blockSize r (buckets K) n) (h : good (pool reg j) x)
    (c : Letter r) :
    let μ := (blockSize r (buckets K) n:ℝ) / ((r:ℝ)+1)
    9/10*μ ≤ observed reg x j c ∧ (observed reg x j c:ℝ) ≤ 11/10*μ := by
  have hh := tenth_bounds H.scale_ok h c
  rw [hs] at hh
  exact hh

theorem current (H : Ready r K n T) (reg : LayoutMap n r K A)
    (x : Word n r) (j : Query r K)
    (hs : (pool reg j).card = blockSize r (buckets K) n) (h : good (pool reg j) x)
    (l : ℕ) (hl : l ≤ length T K n - 1) :
    ∃ B : Band, B.f = observed reg x j (left j.2) + observed reg x j (right j.2) ∧
      B.w = length T K n - 1 ∧ observed reg x j (left j.2) = B.k+l ∧
      blockSize r (buckets K) n ≤ 4*(r+1)*B.f ∧ B.f ≤ 4*B.k ∧
      4*(B.k+B.w) ≤ 3*B.f :=
  certified_band r (all_letters H reg x j hs h _) (all_letters H reg x j hs h _) H.width hl

#print axioms ready
#print axioms all_letters
#print axioms current
end Dasef.Safe
