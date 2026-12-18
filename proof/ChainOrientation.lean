import ChainBand
import Endpoint

/-! # Physical site permutations and the endpoint law

An orientation maps physical labels to the fixed reference labels. We
relabel chains and both extension pools, leaving the requested physical
outcome fixed. This connects the actual oriented resampling experiment
to the endpoint averages in Endpoint.
-/

noncomputable section
open Finset

namespace Dasef.Designation.Block

private theorem inverse_map {α : Type} (σ : Equiv.Perm α) (X : Finset α) :
    (X.map σ.symm.toEmbedding).map σ.toEmbedding = X := by
  ext
  simp

variable (p : Block) (σ : Equiv.Perm (Fin p.f))

abbrev transport : Block where
  f := p.f
  k := p.k
  w := p.w
  c := p.c
  feasible := p.feasible
  owner X := p.owner (X.map σ.toEmbedding)
  comparable X Y hl hu hl' hu' h := by
    have ho := p.comparable (X.map σ.toEmbedding) (Y.map σ.toEmbedding)
      (by rw [card_map]; exact hl) (by rw [card_map]; exact hu)
      (by rw [card_map]; exact hl') (by rw [card_map]; exact hu') h
    exact ho.imp map_subset_map.mp map_subset_map.mp
  pivot := p.pivot
  band := p.band
  cross d := by
    obtain ⟨X,hX,ho⟩ := p.cross d
    exact ⟨X.map σ.symm.toEmbedding, (card_map _).trans hX, by rw [inverse_map, ho]⟩
  first d := (p.first d).map σ.symm.toEmbedding
  last d := (p.last d).map σ.symm.toEmbedding
  first_ok d := by
    rw [card_map, inverse_map]
    exact p.first_ok d
  last_ok d := by
    rw [card_map, inverse_map]
    exact p.last_ok d
  spans X hl hu := by
    obtain ⟨hlo, hup⟩ := p.spans (X.map σ.toEmbedding)
      (by rw [card_map]; exact hl) (by rw [card_map]; exact hu)
    exact ⟨map_symm_subset.mpr hlo, subset_map_symm.mpr hup⟩
  request := p.request

theorem transport_lows (d : Fin p.c) (X : Finset (Fin p.f)) :
    X ∈ (p.transport σ).lows d ↔ X.map σ.toEmbedding ∈ p.lows d := by
  change X ∈ ((p.first d).map σ.symm.toEmbedding).powersetCard p.k ↔ _
  rw [lows, mem_powersetCard, mem_powersetCard, subset_map_symm, card_map]

theorem transport_highs (d : Fin p.c) (X : Finset (Fin p.f)) :
    X ∈ (p.transport σ).highs d ↔ X.map σ.toEmbedding ∈ p.highs d := by
  simp [highs, transport, map_symm_subset]

theorem transport_lower (X : Finset (Fin p.f)) :
    (p.transport σ).lower X = oriented p.lower X σ := by
  unfold oriented lower
  apply congrArg (draw (univ : Finset (Fin p.c)))
  funext d
  have he : ((p.transport σ).lows d).card = (p.lows d).card := by
    rw [lows_card, lows_card]
    exact congrArg (fun r => Nat.choose r p.k) (card_map σ.symm.toEmbedding)
  unfold point
  simp only [p.transport_lows σ d X, he]

theorem transport_upper (X : Finset (Fin p.f)) :
    (p.transport σ).upper X = oriented p.upper X σ := by
  unfold oriented upper
  apply congrArg (draw (univ : Finset (Fin p.c)))
  funext d
  have he : ((p.transport σ).highs d).card = (p.highs d).card := by
    rw [highs_card, highs_card]
    simp [transport]
  unfold point
  simp only [p.transport_highs σ d X, he]

theorem transport_resample :
    (p.transport σ).resample =
      match p.request with
      | .earlier H => oriented p.upper H σ
      | .current _ => 1 / (p.c : ℝ)
      | .later G => oriented p.lower G σ := by
  rw [resample_eq, factor]
  rw [show (p.transport σ).request = p.request by rfl]
  cases p.request with
  | earlier H => exact p.transport_upper σ H
  | current _ => rfl
  | later G => exact p.transport_lower σ G

theorem transport_lower_mean (G : Finset (Fin p.f)) (hG : G.card = p.k) :
    draw univ (fun σ => (p.transport σ).lower G) = 1 / (p.f.choose p.k : ℝ) := by
  simp_rw [transport_lower]
  exact p.lower_mean G hG

theorem transport_upper_mean (H : Finset (Fin p.f)) (hH : H.card = p.k + p.w) :
    draw univ (fun σ => (p.transport σ).upper H) = 1 / (p.f.choose (p.k + p.w) : ℝ) := by
  simp_rw [transport_upper]
  exact p.upper_mean H hH

#print axioms transport_lows
#print axioms transport_highs
#print axioms transport_lower
#print axioms transport_upper
#print axioms transport_resample
#print axioms transport_lower_mean
#print axioms transport_upper_mean

end Dasef.Designation.Block


namespace Dasef.Chains.Band
open Dasef.Designation

variable (b : Band) (σ : Equiv.Perm (Fin b.f)) (request : Request b.f b.count)

/-- A fixed reference decomposition, transported to the physical positions. -/
def orientedBlock : Block := (b.block b.canonical request).transport σ

theorem oriented_owner (X : Finset (Fin b.f)) :
    (b.orientedBlock σ request).owner X = b.owner b.canonical (X.map σ.toEmbedding) := rfl

theorem oriented_ranks (d : Fin b.count) (t : ℕ) :
    (∃ X : Finset (Fin b.f), X.card = t ∧ b.k ≤ X.card ∧ X.card ≤ b.k + b.w ∧
      (b.orientedBlock σ request).owner X = d) ↔
      b.firstRank b.canonical d ≤ t ∧ t ≤ b.lastRank b.canonical d := by
  rw [← b.occupied_rank_iff b.canonical d t]
  constructor
  · rintro ⟨X,hr,hl,hu,ho⟩
    refine ⟨X.map σ.toEmbedding,?_⟩
    rw [card_map]
    exact ⟨hr,hl,hu,ho⟩
  · rintro ⟨X,hr,hl,hu,ho⟩
    refine ⟨X.map σ.symm.toEmbedding,?_⟩
    rw [card_map, oriented_owner, Block.inverse_map]
    exact ⟨hr,hl,hu,ho⟩

theorem oriented_resample :
    (b.orientedBlock σ request).resample =
      match request with
      | .earlier H => Block.oriented (b.block b.canonical request).upper H σ
      | .current _ => 1 / (b.count : ℝ)
      | .later G => Block.oriented (b.block b.canonical request).lower G σ := by
  refine ((b.block b.canonical request).transport_resample σ).trans ?_
  cases request <;> rfl

#print axioms oriented_owner
#print axioms oriented_ranks
#print axioms oriented_resample

end Dasef.Chains.Band
