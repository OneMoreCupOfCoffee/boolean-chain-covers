import EnvelopeEvent
import EnvelopeGrid
import EnvelopeWord
import Drift
import Speed

/-! Likelihood estimate on the actual rounded grid and synchronized law.
There is no unproved probability bound among the hypotheses. -/
noncomputable section
namespace Dasef.Envelope
open Finset Corner Words Filter

variable {r : ℕ} {T : ℝ}

theorem earlier (hr : 0 < r) (hT : 0 < T) (a : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Uniform r K n T ((1/(K:ℝ))^a) := by
  let m := 8*a+1
  have hm : 8*a < m := Nat.lt_succ_self _
  filter_upwards [Speed.eventually_large r,rate r T hm] with K hk hrate
  filter_upwards [hrate,Buffer.spacious hr (Speed.bucket_pos hk) hT.le (2*m),
    Drift.correction hk.hk hT r] with n hsmall hs hdrift
  intro Z reg hsize t g marg start htot hrank hstart
  obtain ⟨post,hpost,hres⟩ := hdrift t marg start htot hstart.1 hrank hstart.2
  have e := Speed.bounds hr hT.le hs.hn hk g t
  exact (word reg t g marg post start (Nat.succ_pos _) hk hs e hsize htot hrank
    hpost hres).trans (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))

theorem physical (hr : 0 < r) (hT : 0 < T) (a : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Experiment r K n T ((1/(K:ℝ))^a) := by
  filter_upwards [earlier hr hT a, eventually_gt_atTop 0] with K hu hk
  filter_upwards [hu, experiment hk hT] with n hn he using he hn

theorem exceptional (hr : 0 < r) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Grid r K n T ε :=
  grid_of_uniform hr hT hε (earlier hr hT (3*r+3))

#print axioms earlier
#print axioms physical
#print axioms exceptional
end Dasef.Envelope
