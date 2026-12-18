import JointMarkOrder

/-! Exact one-residue marginal of the entire order. The target must be hit
at its specified time and sufficient sites must remain for the later steps. -/
noncomputable section
namespace Dasef.JointMark
open Finset Designation Designation.Block Restriction
variable {f : ℕ}

theorem extend_inj (X : Finset (Fin f)) : Function.Injective (extend X) := by
  intro S T h
  ext j
  have hj : free X j ∈ extend X S ↔ free X j ∈ extend X T := by rw [h]
  simpa only [extend, mem_union, free_mem, mem_map', false_or] using hj

theorem extend_onto (X A : Finset (Fin f)) (h : X ⊆ A) :
    ∃ S, extend X S = A := by
  refine ⟨univ.filter (fun j => free X j ∈ A), ?_⟩
  have hu : univ.map (free X) = univ \ X := by
    unfold free
    rw [map_orderEmbOfFin_univ]
  ext j
  rw [extend, mem_union]
  constructor
  · rintro (hj|hj)
    · exact h hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact (mem_filter.mp hi).2
  · intro hj
    by_cases hx : j ∈ X
    · exact Or.inl hx
    have hm : j ∈ univ.map (free X) := hu.symm ▸ mem_sdiff.mpr ⟨mem_univ _,hx⟩
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hm
    exact Or.inr (mem_map.mpr ⟨i, mem_filter.mpr ⟨hi,hj⟩, rfl⟩)

/-- A feasible target containing the starting set is uniform on its layer. -/
theorem hit (X A : Finset (Fin f)) (u : ℕ) (hx : X ⊆ A) (hu : X.card + u = A.card) :
    (∑ π : Order f, if state X π u = A then weight π else 0) =
      1 / ((f - X.card).choose u : ℝ) := by
  obtain ⟨S,rfl⟩ := extend_onto X A hx
  rw [extend_card] at hu
  have hs : S.card = u := (Nat.add_left_cancel hu).symm
  let B := (univ : Finset (Fin (f - X.card))).filter fun i => i.val < u
  have hb : B.card = u := by
    have hle : u ≤ f - X.card := by simpa [hs] using card_le_univ S
    unfold B
    rw [Fin.card_filter_val_lt, min_eq_right hle]
  let P := fun Y => if Y = S then (1 : ℝ) else 0
  have hp : (∑ Y ∈ rank (f-X.card) u, P Y) = 1 := by simp [P,hs]
  let F := oriented P B
  calc
    _ = mean (fun π : Order f => F (order X π)) := by
      rw [mean, sum_div]
      refine sum_congr rfl fun π _ => ?_
      change (if extend X _ = extend X S then weight π else 0) =
        (if Chains.initial (order X π) u = S then (1 : ℝ) else 0) / _
      simp only [(extend_inj X).eq_iff]
      split <;> simp [weight]
    _ = mean (fun τ : Order (f-X.card) => F τ.symm) :=
      Orient.average_ranks (free X) (fun τ => F τ.symm)
    _ = mean F := mean_equiv (Equiv.inv (Order (f-X.card))) F
    _ = _ := by
      have ht := orientation_mean P hp B hb
      rw [draw, card_univ] at ht
      exact ht

/-- The probability counts valid continuations only, even if the target
itself was reached before the order ran out. -/
theorem law (X A : Finset (Fin f)) (u v : ℕ) :
    (∑ π : Order f, if X.card + (u + v) ≤ f ∧ state X π u = A then weight π else 0) =
      moves (fun Y => if Y = A then moves (fun _ => 1) v Y else 0) u X := by
  change _ = (Marker.mk f A u v).mass X
  rw [Marker.mass_eq]
  change _ = if v ≤ f - A.card ∧ X ⊆ A ∧ X.card + u = A.card then
    1 / ((f - A.card + u).choose u : ℝ) else 0
  have ha : A.card ≤ f := by simpa using card_le_univ A
  by_cases h : v ≤ f - A.card ∧ X ⊆ A ∧ X.card + u = A.card
  · have hu : X.card + (u + v) ≤ f := by omega
    have hb : f - A.card + u = f - X.card := by omega
    rw [ite_eq_left h,hb]
    simp only [hu,true_and]
    exact hit X A u h.2.1 h.2.2
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro π _
    apply ite_eq_right
    rintro ⟨hu, he⟩
    have hs := mono X π (Nat.zero_le u)
    rw [start,he] at hs
    have hc := card X π u
    rw [he] at hc
    exact h ⟨by omega,hs,by omega⟩

#print axioms extend_inj
#print axioms extend_onto
#print axioms hit
#print axioms law
end Dasef.JointMark
