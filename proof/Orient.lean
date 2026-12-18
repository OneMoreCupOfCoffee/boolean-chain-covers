import ChainOrientation

/-! The physical chain decomposition is the pullback of a fixed one.
Physical pivot indices change under this pullback. Reindex the uniform
draw over chains before applying either endpoint law. -/

noncomputable section
namespace Dasef.Chains.Band
open Finset Designation

variable (b : Band) (σ : Equiv.Perm (Fin b.f))

def physical : SCD b.cube where
  Label := b.canonical.Label
  owner X := b.canonical.owner (X.map σ.toEmbedding)
  low := b.canonical.low
  bounds X _ := by
    have h := b.canonical.bounds (X.map σ.toEmbedding) (subset_univ _)
    rw [card_map] at h
    exact h
  level X _ t hl hu := by
    obtain ⟨Y,_,hr,ho⟩ := b.canonical.level (X.map σ.toEmbedding) (subset_univ _) t hl hu
    exact ⟨Y.map σ.symm.toEmbedding,subset_univ _,(card_map _).trans hr,by
      rw [show (Y.map σ.symm.toEmbedding).map σ.toEmbedding = Y by ext; simp]
      exact ho⟩
  nested X _ Y _ ho hr := map_subset_map.mp
    (b.canonical.nested (X.map σ.toEmbedding) (subset_univ _)
      (Y.map σ.toEmbedding) (subset_univ _) ho (by rw [card_map,card_map]; exact hr))

private def idx (d : Fin b.count) : Fin b.count :=
  Classical.choose (b.anchor_surj ((b.anchor d).map σ.toEmbedding)
    ((card_map _).trans (b.anchor_rank d)))

private theorem idx_spec (d : Fin b.count) :
    b.anchor (b.idx σ d) = (b.anchor d).map σ.toEmbedding :=
  Classical.choose_spec (b.anchor_surj _ ((card_map _).trans (b.anchor_rank d)))

def relabel : Equiv.Perm (Fin b.count) where
  toFun := b.idx σ
  invFun := b.idx σ.symm
  left_inv d := by
    apply b.anchor_injective
    rw [idx_spec, idx_spec]
    ext
    simp
  right_inv d := by
    apply b.anchor_injective
    rw [idx_spec, idx_spec]
    ext
    simp

theorem physical_label (d : Fin b.count) :
    b.label (b.physical σ) d = b.label b.canonical (b.relabel σ d) := by
  change _ = b.canonical.owner (b.anchor (b.idx σ d))
  rw [idx_spec]
  rfl

theorem physical_owner (X : Finset (Fin b.f)) (h : b.k ≤ X.card ∧ X.card ≤ b.k+b.w) :
    b.relabel σ (b.owner (b.physical σ) X) = b.owner b.canonical (X.map σ.toEmbedding) := by
  apply b.label_injective
  rw [← physical_label, owner_ok _ _ _ h, owner_ok _ _ _ (by rw [card_map]; exact h)]
  rfl

theorem physical_first (d : Fin b.count) :
    b.first (b.physical σ) d =
      (b.first b.canonical (b.relabel σ d)).map σ.symm.toEmbedding := by
  obtain ⟨hr,hl,hu,ho⟩ := b.first_spec (b.physical σ) d
  obtain ⟨hr',hl',hu',ho'⟩ := b.first_spec b.canonical (b.relabel σ d)
  have h := b.physical_owner σ (b.first (b.physical σ) d) ⟨hl,hu⟩
  rw [ho] at h
  have he := (b.owner_iff b.canonical _ _ (by rw [card_map]; exact ⟨hl,hu⟩)
    ⟨hl',hu'⟩).mp (h.symm.trans ho'.symm)
  have hm := b.canonical.rank_unique (subset_univ _) (subset_univ _) he (by
    rw [card_map, hr, hr', firstRank, firstRank, physical_label]
    rfl)
  rw [← hm]
  ext
  simp

theorem physical_last (d : Fin b.count) :
    b.last (b.physical σ) d =
      (b.last b.canonical (b.relabel σ d)).map σ.symm.toEmbedding := by
  obtain ⟨hr,hl,hu,ho⟩ := b.last_spec (b.physical σ) d
  obtain ⟨hr',hl',hu',ho'⟩ := b.last_spec b.canonical (b.relabel σ d)
  have h := b.physical_owner σ (b.last (b.physical σ) d) ⟨hl,hu⟩
  rw [ho] at h
  have he := (b.owner_iff b.canonical _ _ (by rw [card_map]; exact ⟨hl,hu⟩)
    ⟨hl',hu'⟩).mp (h.symm.trans ho'.symm)
  have hm := b.canonical.rank_unique (subset_univ _) (subset_univ _) he (by
    rw [card_map, hr, hr', lastRank, lastRank, physical_label]
    rfl)
  rw [← hm]
  ext
  simp

variable (request : Request b.f b.count)

theorem physical_upper (X : Finset (Fin b.f)) :
    (b.block (b.physical σ) request).upper X =
      Block.oriented (b.block b.canonical request).upper X σ := by
  refine Eq.trans ?_ ((b.block b.canonical request).transport_upper σ X)
  unfold Block.upper draw
  congr 1
  refine Fintype.sum_equiv (b.relabel σ) _ _ fun d => ?_
  change Block.point (((univ : Finset (Fin b.f)).powersetCard (b.k+b.w)).filter
    (b.last (b.physical σ) d ⊆ ·)) X = _
  rw [physical_last]
  rfl

theorem physical_lower (X : Finset (Fin b.f)) :
    (b.block (b.physical σ) request).lower X =
      Block.oriented (b.block b.canonical request).lower X σ := by
  refine Eq.trans ?_ ((b.block b.canonical request).transport_lower σ X)
  unfold Block.lower draw
  congr 1
  refine Fintype.sum_equiv (b.relabel σ) _ _ fun d => ?_
  change Block.point ((b.first (b.physical σ) d).powersetCard b.k) X = _
  rw [physical_first]
  rfl

#print axioms physical_label
#print axioms physical_owner
#print axioms physical_first
#print axioms physical_last
#print axioms physical_upper
#print axioms physical_lower
end Dasef.Chains.Band
