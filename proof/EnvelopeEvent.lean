import EnvelopeDef
import DriftExist
import SpeedLayout

/-! Existence of physical layouts, layers and normalized probability
spaces. No conditional-on-marker law appears in this experiment. -/
noncomputable section
namespace Dasef.Envelope
open Filter Finset Corner Words Conditional
open scoped Classical

def Experiment (r K n : ℕ) (T p : ℝ) : Prop :=
  ∀ (Z : Type) (labels : Fin r → Fin (regionSize n) → Z),
    ∃ (reg : LayoutMap n r K Z) (start : Letter r → ℕ),
      (∀ j, (pool reg j).card = blockSize r (buckets K) n) ∧
      (∀ j z, (univ.filter fun x => reg x = .inl (j,z)).card =
          (univ.filter fun i => labels j i = z).card) ∧
      baseAt T n start ∧ 0 < Fintype.card (Row n start) ∧
      ∀ t : Fin r → Fin K, ∃ marg : Letter r → ℕ,
        (∑ j, marg j = n) ∧ Buffer.ranksAt T n t marg ∧
        0 < Fintype.card (Row n marg) ∧
        ∀ g : Fin r → Corner.Group K,
          count reg t (length T K n - 1) g marg start / (Fintype.card (Row n marg) : ℝ) ≤ p

theorem experiment {r K : ℕ} {T p : ℝ} (hk : 0 < K) (ht : 0 < T) :
    ∀ᶠ n : ℕ in atTop, Uniform r K n T p → Experiment r K n T p := by
  filter_upwards [Speed.layout r K, Drift.exists_margins hk ht r] with n hl hm
  intro hu Z labels
  obtain ⟨reg,hreg,hlabels⟩ := hl Z labels
  obtain ⟨start,hstart,hrank⟩ := hm.1
  have hs : baseAt T n start := ⟨hstart,hrank⟩
  refine ⟨reg,start,hreg,hlabels,hs,?_,?_⟩
  · rw [layer_size _ hstart]
    exact Nat.multinomial_pos _ _
  intro t
  obtain ⟨m,htot,he⟩ := hm.2 t (fun _ => 0) (fun _ => Nat.zero_le _)
  have ha : Buffer.ranksAt T n t m := fun j => by simpa using he j
  have hp : 0 < Fintype.card (Row n m) := by
    rw [layer_size _ htot]
    exact Nat.multinomial_pos _ _
  refine ⟨m,htot,ha,hp,?_⟩
  intro g
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < Fintype.card (Row n m)),
      mul_comm p, layer_size _ htot]
  exact hu reg hreg t g m start htot ha hs

#print axioms experiment
end Dasef.Envelope
