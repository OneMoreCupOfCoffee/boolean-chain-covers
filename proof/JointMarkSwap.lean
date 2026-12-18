import JointMarkLaw

/-! Swapping any two initially unused sites permutes the entire sampled path.
After fixing the first checkpoint, all sites outside its target are still
exchangeable, including when the path has exhausted its last site. -/
noncomputable section
namespace Dasef.JointMark
open Finset
variable {f : ℕ}

private theorem fixed_swap (X : Finset (Fin f)) (a b : Fin f) (ha : a ∉ X) (hb : b ∉ X) :
    X.map (Equiv.swap a b).toEmbedding = X := by
  ext j
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases hj : j = a
  · simp [hj,ha,hb]
  by_cases hk : j = b
  · simp [hk,ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne hj hk]

private theorem free_surj (X : Finset (Fin f)) (a : Fin f) (ha : a ∉ X) :
    ∃ i, free X i = a := by
  have hu : univ.map (free X) = univ \ X := by
    unfold free
    rw [map_orderEmbOfFin_univ]
  obtain ⟨i,_,hi⟩ := mem_map.mp (show a ∈ univ.map (free X) from
    hu.symm ▸ mem_sdiff.mpr ⟨mem_univ _,ha⟩)
  exact ⟨i,hi⟩

theorem state_swap (X : Finset (Fin f)) (π : Order f) (k : ℕ) (a b : Fin f)
    (ha : a ∉ X) (hb : b ∉ X) :
    state X ((Equiv.swap a b).trans π) k =
      (state X π k).map (Equiv.swap a b).toEmbedding := by
  obtain ⟨i,rfl⟩ := free_surj X a ha
  obtain ⟨j,rfl⟩ := free_surj X b hb
  let σ := Equiv.swap (free X i) (free X j)
  let τ := Equiv.swap i j
  have he : (free X).trans (σ.trans π).toEmbedding =
      τ.toEmbedding.trans ((free X).trans π.toEmbedding) := by
    ext y : 1
    exact congrArg π ((free X).injective.swap_apply i j y)
  have ho : order X (σ.trans π) = (order X π).trans τ := by
    unfold order
    rw [he,Orient.precompose]
    rfl
  change extend X (Chains.initial (order X (σ.trans π)) k) =
    (extend X (Chains.initial (order X π) k)).map σ.toEmbedding
  rw [ho,extend,extend,map_union,show X.map σ.toEmbedding = X from fixed_swap X _ _ ha hb]
  congr 1
  unfold Chains.initial
  rw [map_map,map_map,map_map]
  congr 1
  ext y : 1
  exact ((free X).injective.swap_apply i j (order X π y)).symm

/-- First hit with sufficient reserve and one specified site present by time w. -/
def site (X A : Finset (Fin f)) (u v w : ℕ) (a : Fin f) : ℝ :=
  ∑ π : Order f, if (X.card + (u + v) ≤ f ∧ state X π u = A) ∧
    a ∈ state X π w then weight π else 0

theorem exchange (X A : Finset (Fin f)) (u v w : ℕ) (a b : Fin f)
    (hx : X ⊆ A) (ha : a ∉ A) (hb : b ∉ A) :
    site X A u v w a = site X A u v w b := by
  have ha' : a ∉ X := fun h => ha (hx h)
  have hb' : b ∉ X := fun h => hb (hx h)
  let σ := Equiv.swap a b
  have hh (Y : Finset (Fin f)) : Y.map σ.toEmbedding = A ↔ Y = A := by
    exact (map_injective σ.toEmbedding).eq_iff' (fixed_swap A a b ha hb)
  unfold site
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
  change _ = if (X.card + (u + v) ≤ f ∧ state X (σ.trans π) u = A) ∧
    b ∈ state X (σ.trans π) w then weight (σ.trans π) else 0
  rw [state_swap X π u a b ha' hb',state_swap X π w a b ha' hb']
  simp only [hh,σ,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_right,weight]

#print axioms state_swap
#print axioms exchange
end Dasef.JointMark
