import DriftDenom
import EnvelopeDef
import Mathlib.Data.ZMod.Basic

/-! Physical fibre bounds at the marker alphabet cardinality including
the current group, permutation and seed. -/
noncomputable section
namespace Dasef.Stamp
open Finset Filter Topology Drift Corner Words Layout Realization Envelope
open scoped Classical

def modulus (r K n : ℕ) := buckets K * r.factorial * seedCount n
def multiplier (r K : ℕ) : ℝ := ↑(buckets K * r.factorial)
def upper (r K : ℕ) := overhead r (1/fraction r) (fraction r) (multiplier r K)
def lower (r K : ℕ) := allowance r (1/fraction r) (fraction r) (multiplier r K)

variable {r K n : ℕ} {T : ℝ}

theorem limits (r K : ℕ) :
    Tendsto (upper r K) atTop (𝓝 1) ∧ Tendsto (lower r K) atTop (𝓝 1) :=
  ⟨overhead_limit r (one_div_pos.mpr (fraction_pos r)) (fraction_pos r) _,
   allowance_limit r (one_div_pos.mpr (fraction_pos r)) (fraction_pos r) _⟩

theorem alphabet (h : Speed.Large r K) (hn : 0 < n) :
    0 < modulus r K n := by
  have hb := Speed.bucket_pos h
  have hp : 0 < seedCount n := Nat.ceil_pos.mpr (by positivity)
  unfold modulus
  positivity

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

def Normalized (reg : LayoutMap n r K A) (start : Letter r → ℕ) : Prop :=
  ∀ [NeZero K] (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r),
    d.region = reg → ∀ H : Fin r → Fin K → A,
    let N : ℝ := (fibre d H (Fibre.initial start)).card
    let L : ℝ := Nat.multinomial univ start
    let M : ℝ := modulus r K n
    0 < N ∧ lower r K n * L / M^r ≤ N ∧ N ≤ upper r K n * L / M^r

def residue (reg : LayoutMap n r K A) (x : Fin n) : Option (Fin r × A) :=
  match reg x with
  | .inl z => some z
  | .inr _ => none

theorem normalize (h : Speed.Large r K) (ht : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A],
      Fintype.card A = modulus r K n → ∀ (reg : LayoutMap n r K A)
      (s : Option (Fin r) → ℕ) (labels : ∀ j, Fin (s (some j)) → A)
      (e : Layers.Sites s ≃ Fin n),
      (∑ j, s j = n) → (∀ j, s (some j) = regionSize n) →
      Fibre.Balanced s labels → (∀ x, residue reg (e x) = Fibre.tag s labels x) →
      ∀ start : Letter r → ℕ, baseAt T n start → Normalized reg start := by
  have hb := Speed.bucket_pos h
  have hd : 0 < multiplier r K := by unfold multiplier; positivity
  filter_upwards [denominator ht hd r] with n ha
  intro A _ _ _ hM reg s labels e hs hrows hlabels he start hstart _ d heq H
  have hcard : (Fintype.card A:ℝ) ≤ multiplier r K * seedCount n := by
    rw [hM,modulus,multiplier,Nat.cast_mul]
  have htag : ∀ x, d.residue (e x) = Fibre.tag s labels x := by
    intro x
    rw [← he x,← heq]
    unfold Layout.Plan.residue residue
    cases d.region (e x) <;> rfl
  have hh := ha s hs hrows start hstart.1 hstart.2 hcard labels hlabels d e htag H
  rw [hM] at hh
  exact hh

#print axioms limits
#print axioms alphabet
#print axioms normalize
end Dasef.Stamp
