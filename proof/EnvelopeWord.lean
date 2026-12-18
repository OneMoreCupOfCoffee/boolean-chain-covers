import EnvelopeDef
import SpeedStatement
import CensusTail

/-! Eliminate the numeric window and curvature assumptions from the
word-count estimate by using the physical row sizes. -/
noncomputable section
namespace Dasef.Envelope
open Finset Corner Words Real Filter
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite
set_option synthInstance.maxSize 512

variable {r K n m : ℕ} {T : ℝ} {Z : Type}

set_option maxHeartbeats 1800000 in
theorem word (reg : LayoutMap n r K Z) (t : Fin r → Fin K)
    (g : Fin r → Corner.Group K) (marg post start : Letter r → ℕ)
    (hm : 0 < m) (H : Speed.Large r K) (s : Buffer.Space r (buckets K) n (2*m) T)
    (e : Speed.Estimates r K n T g t)
    (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n)
    (htot : ∑ j, marg j = n) (hranks : Buffer.ranksAt T n t marg)
    (hpost : ∀ j, (marg j : ℤ) + Mix.total t (length T K n - 1) j = post j)
    (hres : 1 - theta K/2 ≤ (Nat.multinomial univ post : ℝ) / Nat.multinomial univ start) :
    count reg t (length T K n - 1) g marg start ≤
      (Nat.multinomial univ marg:ℝ) * bound r m T K n := by
  have hi := Census.ordinary_card g
  have he : Census.size n g = Buffer.rows r (buckets K) n := by
    funext j; cases j <;> rfl
  have hx : 0 < Buffer.x n := lt_of_lt_of_le zero_lt_one s.wide.one
  have ht := s.ht
  have hH : 0 ≤ Buffer.jump r T * √(n:ℝ) := by unfold Buffer.jump; positivity
  have h := Census.raw reg t (length T K n - 1) g marg post start hm s.hr H.ht H.hB
    e.hfree hsize htot (Buffer.special r (buckets K) n) (Buffer.radius n)
    e.hL (Buffer.zpos s) e.hA e.hW e.hc e.hb e.hmean e.hvar
    (fun j => Buffer.radius_nonneg j n) (Buffer.window s hi)
    hH (Buffer.delta_nonneg r (buckets K) T n) (show 0 < Buffer.x n^12 by positivity)
    e.hd (Buffer.budget s hi)
    (Buffer.positive t marg _ s.wide H.hk s.ht htot hranks e.hu)
    (by rw [he]; exact Buffer.all_centers s hi H.hk t marg htot hranks _ e.hu)
    hpost hres
  dsimp only at h
  rw [hi, he, Buffer.loss hi n s.hn, mul_comm (_ ^ m) (Combine.cap _ _ _),
    ← mul_assoc (Moments.cost _)] at h
  exact h

#print axioms word
end Dasef.Envelope
