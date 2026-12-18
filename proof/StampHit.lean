import Stamp
import RetainMix
import StockRate
import SeedDecay

/-! Supply the exact fibre input of Mix.retained for each plan. The
three losses in its lower bound vanish in the required order. -/
noncomputable section
namespace Dasef.Stamp
open Filter Finset Topology Layout Realization Corner Words Drift
open scoped Classical

variable {r K n : ℕ} {A : Type} [AddCommGroup A] [DecidableEq A]
    {reg : LayoutMap n r K A} {start : Letter r → ℕ}

theorem price_input [NeZero K] (h : Normalized reg start)
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r)
    (he : d.region = reg) (H : Fin r → Fin K → A) :
    ((fibre d H (Fibre.initial start)).card : ℝ) ≤
      upper r K n * (Nat.multinomial univ start:ℝ) /
        ((↑(Fintype.card (Corner.Group K) * r.factorial *
            Fintype.card (Fin (seedCount n))):ℝ)^r) := by
  rw [show Fintype.card (Corner.Group K) = buckets K from Fintype.card_fin _, Fintype.card_fin]
  exact (h d he H).2.2

def keep (r K n : ℕ) :=
  Retain.discount r K (upper r K n) (Stock.rate r n) (SeedDecay.deficit n) *
    ((1-theta K)/(1+theta K))

theorem keep_limit (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, 1-ε < keep r K n := by
  filter_upwards [Retain.theta_limit.eventually (lt_mem_nhds
    (show 1-ε < (1:ℝ) by linarith))] with K hK
  have h := (Retain.tends r K (limits r K).1 (Stock.rate_limit r)
    SeedDecay.deficit_limit).mul_const ((1-theta K)/(1+theta K))
  rw [one_mul] at h
  exact h.eventually (lt_mem_nhds hK)

#print axioms price_input
#print axioms keep_limit
end Dasef.Stamp
