import OuterMerge
import OuterTail
import OuterWindow
import JointGrid

/-! The auxiliary layout and the relaxed tail are chosen before
the width of the final grid. This closes its entire exterior at once. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

variable {δ : ℝ}

theorem far_cover (hr : 0 < r) (hd : 0 < δ) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n : ℕ in atTop,
      ∃ Q : Central.Perms n, (Q.card:ℝ) ≤ δ * Balance.coefficient r n ∧
        ∀ x : Word n r, Distant U x → Central.hits Q x := by
  obtain ⟨K,hp,hb⟩ := ((prepare hr zero_lt_one (show 0 < δ/4 by positivity)).and
    (Speed.eventually_large r)).exists
  obtain ⟨A,hA,hsize⟩ := scale hr (Speed.bucket_pos hb)
  obtain ⟨C,hC,hvolume⟩ := volume r
  have hf : 0 ≤ factor r C A := by unfold factor; positivity
  let η := δ / 2 / (factor r C A + 1)
  have hη : 0 < η := by unfold η; positivity
  have hcost : factor r C A * η ≤ δ/2 := by
    have hh : (factor r C A + 1) * η = δ/2 := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨U,hU,hsmall⟩ := small r hη
  refine ⟨U,hU,?_⟩
  filter_upwards [hp,hsize,hvolume,hsmall] with n hn hL hv ht
  obtain ⟨i,⟨p⟩⟩ := hn
  obtain ⟨L,hl,hu,hb',hw⟩ := hL
  exact auxiliary p hC hη hcost hl hu hb' hw hv ht

theorem exterior (hr : 0 < r) (hd : 0 < δ) : Joint.Exterior r δ := by
  obtain ⟨U,hU,hu⟩ := far_cover hr hd
  refine ⟨U+2,by positivity,Eventually.of_forall fun K => ?_⟩
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hu,hs.eventually (eventually_ge_atTop ((K:ℝ)+1))] with n hQ hn
  intro _ _ p
  obtain ⟨Q,hq,h⟩ := hQ
  refine ⟨Q,?_,fun x hx => h x (window p hU hn x hx)⟩
  rw [Balance.agreement p.s.max p.s.attained]
  exact hq

theorem all_flags (hr : 0 < r) (γ : ℝ) (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, Central.Target r n γ :=
  Joint.after_exterior hr hg (exterior hr (Partition.allowance_pos hg))

#print axioms far_cover
#print axioms exterior
#print axioms all_flags
end Dasef.Outer
