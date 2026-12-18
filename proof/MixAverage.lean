import MixPlans
import MixSchedule
import ActualAverage

/-! Physical lower bound with the conditional schedule and the exact
likelihood statistic from the joint assignment experiment. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction Packing Realization Words Chains PhysicalAverage
open scoped Classical
attribute [local instance] activeFinite moveFinite

variable {r K : ℕ} {C G A Ω S : Type} [Fintype C] [Fintype G] [DecidableEq G] [Fintype Ω]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)
  (region : Ω → Region r A G (Fin r)) (observed : Ω → Letter r)
  (fixed : Fin r → Equiv.Perm (Fin r))

theorem link (w : ℕ) :
    (∑ a, uniformWeight (State cls hc t pinned) a *
      earlierProduct (plans cls hc t pinned region observed fixed a) t w) =
      raw cls hc t pinned region observed w := by
  rw [← uniform_mean, ← pairs]
  refine Eq.trans ?_ (conditioned cls hc t pinned region observed fixed w)
  apply congrArg mean
  funext p
  rw [← pairs]
  rfl

variable [AddCommGroup A] [Fintype A] [DecidableEq A] [NeZero K] [Fintype S]

theorem bound (w : ℕ) (l base : Fin r → ℕ)
    (h : ∀ a, valid (plans cls hc t pinned region observed fixed a) t w l)
    (D : ∀ a i, S → SCD (band (plans cls hc t pinned region observed fixed a) t w l (h a) i).cube)
    (H : State cls hc t pinned → Seeds r K S → Fin r → Fin K → A)
    (ho : ∀ a s, (∑ x, contribution ((plans cls hc t pinned region observed fixed a).residue x) (observed x)) =
      BandShift.target base (H a s) t w + (l,0))
    (hm : ∀ a s, enough (plans cls hc t pinned region observed fixed a) t (H a s))
    (weights : State cls hc t pinned → Index r K → S → ℝ)
    (hw : ∀ a i x, 0 ≤ weights a i x)
    {ρ N δ : ℝ} (hρ : 0 ≤ ρ) (hN0 : 0 < N) (hδ : δ ≤ 1)
    (hN : ∀ a s, ((fibre (plans cls hc t pinned region observed fixed a) (H a s) base).card : ℝ) ≤ N)
    (hmark : ∀ a s z, let M := marks (plans cls hc t pinned region observed fixed a) t (H a s) z
                      ∀ j < M.u, ρ * (((M.b + M.u - j : ℕ)) : ℝ) ≤ ((M.a - j : ℕ) : ℝ))
    (htest : ∀ a i, 1 - δ ≤ ∑ x, weights a i x *
      (den (plans cls hc t pinned region observed fixed a) t w l (h a) i * (seeded (plans cls hc t pinned region observed fixed a) t w l (h a) (D a) i x).factor))
    (b : State cls hc t pinned) :
    let W := price C G (Equiv.Perm (Fin r) × S) r K
    let L := currentProduct (plans cls hc t pinned region observed fixed b) t w l (h b)
    W * (1 / N) * ρ ^ (∑ j, (t j).val) *
      ((1 - δ) ^ Fintype.card (Index r K) * L) *
      raw cls hc t pinned region observed w ≤
        W * ∑ a, uniformWeight (State cls hc t pinned) a * ∑ s, Average.weight (weights a) s *
          Dasef.Path.sample (atlas (plans cls hc t pinned region observed fixed a) t w l (h a) (fun i => D a i (s i)) (H a s))
            (H a s) t observed (fibre (plans cls hc t pinned region observed fixed a) (H a s) base) := by
  intro W L
  have hW : 0 ≤ W := by unfold W price; positivity
  rw [← link cls hc t pinned region observed fixed w]
  exact Realization.average (uniformWeight (State cls hc t pinned)) uniform_nonneg
    (plans cls hc t pinned region observed fixed) t w l base h D H (fun _ _ => rfl)
    ho hm weights hw hρ hN0 hδ hW hN hmark htest L
    (fun a => fixed_product cls hc t pinned region observed fixed w l h a b)

#print axioms link
#print axioms bound
end Dasef.Mix
