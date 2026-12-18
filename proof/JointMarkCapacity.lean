import JointMarkPrepare
import JointMarkBand

/-! Transfer the marker stock of the actual word through an arbitrary
compatible atlas. The starting plan may have a different target word. -/
noncomputable section
namespace Dasef.Joint
open Filter Topology Finset Corner Words Layout Realization Drift Stamp Gross
open scoped Classical

def coefficient (r K n : ℕ) := (K:ℝ) / (9/10 * (scale n ^ 3 / ((r:ℝ) + 1)))

theorem coefficient_nonneg (r K n : ℕ) : 0 ≤ coefficient r K n := by
  unfold coefficient scale
  positivity

theorem coefficient_limit (r K : ℕ) : Tendsto (coefficient r K) atTop (𝓝 0) := by
  have h : coefficient r K = fun n => ((K:ℝ) / (9/10) * ((r:ℝ)+1)) / scale n ^ 3 := by
    funext n
    rw [coefficient,← div_div,div_div_eq_mul_div]
  rw [h]
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp scale_limit)

variable {r K n : ℕ} {T ε : ℝ}

/-- Count all still-higher letters in the physical row of the observed word. -/
theorem remaining {A : Type} (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r)
    (x : Word n r) (he : Compatible d x) (z : Tag r A) :
    d.mf z - (markView d x z).card =
      ((Gross.row d.region (.inr z)).filter (fun k => x k = right z.1)).card := by
  have hc := congrArg Finset.card (he.markView_map x z)
  rw [card_map] at hc
  refine (congrArg₂ Nat.sub (he.mf z) hc).trans ?_
  exact (retarget d x).larger (fun _ => 0) (fun _ => 0) z |>.trans (by
    apply congrArg Finset.card
    rw [Gross.row,filter_filter]
    have same {P : Fin n → Prop} (a b : DecidablePred P) :
        @Finset.filter _ P a univ = @Finset.filter _ P b univ := by
      rw [Subsingleton.elim a b]
    exact same _ _)

variable [NeZero (modulus r K n)] (p : Prepared r K n T ε)

theorem capacity (hp : stock p)
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)
    (x : Word n r) (hreg : d.region = p.s.reg) (hx : x ∉ exceptions p.s)
    (he : Compatible d x) (z : Tag r (Decode.Alphabet r K n)) :
    9/10 * (scale n ^ 3 / ((r:ℝ) + 1)) ≤ ((d.mf z - (markView d x z).card : ℕ) : ℝ) := by
  have hg := passes (show x ∉ bad p.s.reg from fun h => hx (mem_union_right _ h))
  rw [remaining d x he z,hreg]
  apply le_trans _ (Safe.tenth_bounds p.ready.scale_ok (hg (.inr z)) (right z.1)).1
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hp z) (by positivity)) (by positivity)

#print axioms coefficient_nonneg
#print axioms coefficient_limit
#print axioms remaining
#print axioms capacity
end Dasef.Joint
