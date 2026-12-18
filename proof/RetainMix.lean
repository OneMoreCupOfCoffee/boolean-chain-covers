import MixAverage
import RetainBound

/-! Price of an individual retained tile under the explicit physical
hypotheses, including the two observed tests and the seed tests. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction Packing Realization Words Chains PhysicalAverage
open scoped Classical
attribute [local instance] activeFinite moveFinite

variable {r K : ℕ} {C G A Ω S : Type} [Fintype C] [Fintype G] [DecidableEq G] [Fintype Ω]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)
  (region : Ω → Region r A G (Fin r)) (observed : Ω → Letter r)
  (fixed : Fin r → Equiv.Perm (Fin r))

variable [AddCommGroup A] [Fintype A] [DecidableEq A] [NeZero K] [Fintype S]

variable [Nonempty G] [Nonempty S]

set_option maxHeartbeats 600000 in
theorem retained (w : ℕ) (l base : Fin r → ℕ)
    (h : ∀ a, valid (plans cls hc t pinned region observed fixed a) t w l)
    (D : ∀ a i, S → SCD (band (plans cls hc t pinned region observed fixed a) t w l (h a) i).cube)
    (H : State cls hc t pinned → Seeds r K S → Fin r → Fin K → A)
    (ho : ∀ a s, (∑ x, contribution ((plans cls hc t pinned region observed fixed a).residue x) (observed x)) =
      BandShift.target base (H a s) t w + (l,0))
    (hm : ∀ a s, enough (plans cls hc t pinned region observed fixed a) t (H a s))
    (weights : State cls hc t pinned → Index r K → S → ℝ)
    (hw : ∀ a i x, 0 ≤ weights a i x)
    {ρ δ κ θ L₀ L : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : δ ≤ 1)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : 0 < L₀) (hL : 0 < L) (hκ : 0 < κ)
    (hN : ∀ a s, ((fibre (plans cls hc t pinned region observed fixed a) (H a s) base).card : ℝ) ≤
      κ * L₀ / ((↑(Fintype.card G * r.factorial * Fintype.card S):ℝ)^r))
    (hmark : ∀ a s z, let M := marks (plans cls hc t pinned region observed fixed a) t (H a s) z
                      ∀ j < M.u, ρ * (((M.b + M.u - j : ℕ)) : ℝ) ≤ ((M.a - j : ℕ) : ℝ))
    (htest : ∀ a i, 1 - δ ≤ ∑ x, weights a i x *
      (den (plans cls hc t pinned region observed fixed a) t w l (h a) i * (seeded (plans cls hc t pinned region observed fixed a) t w l (h a) (D a) i x).factor))
    (b : State cls hc t pinned) (B : Fin r → Band)
    (hb : ∀ j, band (plans cls hc t pinned region observed fixed b) t w l (h b) (j,t j) = B j)
    (hs : ¬ (raw cls hc t pinned region observed w < (1-θ)*L₀/L ∨
      (1+θ)*Corner.words B (Corner.first r) < Corner.tiles B)) :
    let W := price C G (Equiv.Perm (Fin r) × S) r K
    Retain.discount r K κ ρ δ * ((1-θ)/(1+θ)) *
        Retain.main r K (Fintype.card G) (Fintype.card C) L ≤
        W * ∑ a, uniformWeight (State cls hc t pinned) a * ∑ s, Average.weight (weights a) s *
          Dasef.Path.sample (atlas (plans cls hc t pinned region observed fixed a) t w l (h a) (fun i => D a i (s i)) (H a s))
            (H a s) t observed (fibre (plans cls hc t pinned region observed fixed a) (H a s) base) := by
  intro W
  refine Retain.retained C S _ _ _ _ (h b) B hb hθ hθ1 h₀ hL hκ hρ hρ1 hδ hs ?_
  exact bound cls hc t pinned region observed fixed w l base h D H ho hm
    weights hw hρ (by positivity) hδ hN hmark htest b

#print axioms retained
end Dasef.Mix
