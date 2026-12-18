import JointThin

/-! A coordinate comparison may depend on the pair. Equalization
turns every directional estimate into a symmetric one. -/
noncomputable section
namespace Dasef.Joint
open Finset
open scoped Classical

theorem symmetric {Ω V : Type} [Fintype Ω] [Fintype V]
    (μ : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o) (hs : ∑ o, μ o = 1)
    (I : Ω → V → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ v, b ≤ chance μ (fun o => I o v)) (κ : ℝ) (hk : 0 ≤ κ)
    {r K : ℕ} (t : V → Fin r → Fin K)
    (he : ∀ u v, u ≠ v → t u = t v → ∀ w, ¬ (thinned I w u ∧ thinned I w v))
    (ho : ∀ u v j, t u j < t v j →
      chance μ (fun o => I o u ∧ I o v) ≤ κ * chance μ (fun o => I o u)) :
    ∃ ν : Ω × (V → Bool) → ℝ, (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w = 1) ∧
      (∀ v, chance ν (fun w => thinned I w v) = b) ∧
      ∀ u v : V, u ≠ v →
        chance ν (fun w => thinned I w u ∧ thinned I w v) ≤ κ * b := by
  obtain ⟨ν,hn,ht,hm,hp⟩ := thin μ hμ hs I b hb hi
  refine ⟨ν,hn,ht,hm,?_⟩
  intro u v hne
  by_cases h : t u = t v
  · have hz : chance ν (fun w => thinned I w u ∧ thinned I w v) = 0 :=
      sum_eq_zero fun w _ => ite_eq_right (he u v hne h w)
    exact hz.trans_le (mul_nonneg hk hb)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rcases lt_or_gt_of_ne hj with hj|hj
  · exact hp u v _ (ho u v j hj)
  have ht' : (fun w => thinned I w u ∧ thinned I w v) =
      (fun w => thinned I w v ∧ thinned I w u) := funext fun _ => propext and_comm
  rw [ht']
  exact hp v u _ (ho v u j hj)

#print axioms symmetric
end Dasef.Joint
