import BlockPath
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-! # Completing a block draw to an order on the free sites

For every draw of positive probability the two extra endpoint sets
and the entire chain piece form a nested family. Sorting the sites by
the number of members of the family that omit them realizes all these
sets as prefixes of one permutation.
-/

noncomputable section
namespace Dasef.Chains
open Finset Designation

variable {n : ℕ}

/-- A permutation is read from left to right, from positions to sites. -/
def initial (π : Equiv.Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  (univ.filter (fun i : Fin n => i.val < r)).map π.toEmbedding

theorem initial_card (π : Equiv.Perm (Fin n)) {r : ℕ} (hr : r ≤ n) :
    (initial π r).card = r := by
  rw [initial, card_map, Fin.card_filter_val_lt, min_eq_right hr]

theorem initial_step (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π i ∉ initial π i.val ∧ initial π (i.val + 1) = insert (π i) (initial π i.val) := by
  constructor
  · simp [initial]
  · ext j
    simp only [initial, mem_insert, mem_map_equiv, mem_filter, mem_univ, true_and]
    rw [← Equiv.symm_apply_eq]
    omega

private def misses (F : Finset (Finset (Fin n))) (i : Fin n) :=
  (F.filter (fun Y => i ∉ Y)).card

private theorem misses_lt (F : Finset (Finset (Fin n)))
    (nested : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X)
    {X : Finset (Fin n)} (hX : X ∈ F) {i j : Fin n} (hi : i ∈ X) (hj : j ∉ X) :
    misses F i < misses F j := by
  apply card_lt_card
  constructor
  · intro Y hY
    obtain ⟨hy, hni⟩ := mem_filter.mp hY
    refine mem_filter.mpr ⟨hy,fun hyj => ?_⟩
    rcases nested X hX Y hy with h | h
    · exact hni (h hi)
    · exact hj (h hyj)
  · intro h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨hX,hj⟩))).2 hi

/-- A single permutation realizes every set in a nested family. -/
theorem common_order (F : Finset (Finset (Fin n)))
    (nested : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X) :
    ∃ π : Equiv.Perm (Fin n), ∀ X ∈ F, initial π X.card = X := by
  let π := Tuple.sort (misses F)
  refine ⟨π,fun X hX => ?_⟩
  have down : ∀ i j : Fin n, j ≤ i → π i ∈ X → π j ∈ X := by
    intro i j h hi
    by_contra hj
    exact (misses_lt F nested hX hi hj).not_ge (Tuple.monotone_sort (misses F) h)
  have eq : univ.filter (fun i => π i ∈ X) = X.map π.symm.toEmbedding := by
    ext
    simp
  ext x
  have hd := Fin.lt_card_filter_univ_iff_apply_of_imp (j := π.symm x)
    (fun i => π i ∈ X) down
  rw [eq,card_map,Equiv.apply_symm_apply] at hd
  simpa only [initial,mem_map_equiv,mem_filter,mem_univ,true_and] using hd

#print axioms initial_card
#print axioms initial_step
#print axioms common_order


private theorem add_ends (F : Finset (Finset (Fin n))) (L U : Finset (Fin n))
    (nested : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X)
    (hLU : L ⊆ U) (bounds : ∀ X ∈ F, L ⊆ X ∧ X ⊆ U) :
    ∀ X ∈ insert L (insert U F), ∀ Y ∈ insert L (insert U F), X ⊆ Y ∨ Y ⊆ X := by
  simp only [mem_insert]
  rintro X (rfl | rfl | hX) Y (rfl | rfl | hY)
  · exact Or.inl Subset.rfl
  · exact Or.inl hLU
  · exact Or.inl (bounds _ hY).1
  · exact Or.inr hLU
  · exact Or.inl Subset.rfl
  · exact Or.inr (bounds _ hY).2
  · exact Or.inr (bounds _ hX).1
  · exact Or.inl (bounds _ hX).2
  · exact nested _ hX _ hY

/-- The family of all in-band members of a specified piece. -/
def piece (p : Block) (d : Fin p.c) : Finset (Finset (Fin p.f)) :=
  univ.filter (fun X => p.k ≤ X.card ∧ X.card ≤ p.k + p.w ∧ p.owner X = d)

theorem mem_piece (p : Block) (d : Fin p.c) (X : Finset (Fin p.f)) :
    X ∈ piece p d ↔ p.k ≤ X.card ∧ X.card ≤ p.k + p.w ∧ p.owner X = d := by
  simp [piece]

theorem complete_piece (p : Block) (d : Fin p.c) (L U : Finset (Fin p.f))
    (hl : L ∈ p.lows d) (hu : U ∈ p.highs d) :
    ∃ π : Equiv.Perm (Fin p.f), initial π p.k = L ∧ initial π (p.k + p.w) = U ∧
      ∀ X ∈ piece p d, initial π X.card = X := by
  obtain ⟨lsub,lc⟩ := mem_powersetCard.mp hl
  obtain ⟨hc,usub⟩ := mem_filter.mp hu
  have uc := (mem_powersetCard.mp hc).2
  have nested : ∀ X ∈ piece p d, ∀ Y ∈ piece p d, X ⊆ Y ∨ Y ⊆ X := by
    intro X hX Y hY
    obtain ⟨lx,ux,ox⟩ := (mem_piece p d X).mp hX
    obtain ⟨ly,uy,oy⟩ := (mem_piece p d Y).mp hY
    exact p.comparable X Y lx ux ly uy (ox.trans oy.symm)
  have bounds : ∀ X ∈ piece p d, L ⊆ X ∧ X ⊆ U := by
    intro X hX
    obtain ⟨lx,ux,ox⟩ := (mem_piece p d X).mp hX
    have h := p.spans X lx ux
    rw [ox] at h
    exact ⟨lsub.trans h.1, h.2.trans usub⟩
  have hLU : L ⊆ U := by
    obtain ⟨X,hr,ho⟩ := p.cross d
    have h := bounds X ((mem_piece p d X).mpr
      ⟨p.band.1.trans hr.ge,hr.le.trans p.band.2,ho⟩)
    exact h.1.trans h.2
  obtain ⟨π,hπ⟩ := common_order _ (add_ends _ L U nested hLU bounds)
  refine ⟨π,?_,?_,fun X hX => hπ X (by simp [hX])⟩
  · rw [← lc]
    exact hπ L (by simp)
  · rw [← uc]
    exact hπ U (by simp)

/-- Every possible draw has an order of the free sites realizing all its
required prefixes. The conclusion is simultaneous for the entire piece. -/
theorem positive_pick (p : Block) (t : Path.Pick p) (ht : 0 < Path.chance p t) :
    ∃ π : Equiv.Perm (Fin p.f), initial π p.k = t.2.1 ∧ initial π (p.k + p.w) = t.2.2 ∧
      ∀ X ∈ piece p t.1, initial π X.card = X := by
  apply complete_piece
  · by_contra h
    simp [Path.chance,Block.point,h] at ht
  · by_contra h
    simp [Path.chance,Block.point,h] at ht

#print axioms mem_piece
#print axioms complete_piece
#print axioms positive_pick

/-- All orders compatible with the drawn endpoints and the entire piece. -/
def orderPool (p : Block) (t : Path.Pick p) : Finset (Equiv.Perm (Fin p.f)) :=
  univ.filter fun π => initial π p.k = t.2.1 ∧ initial π (p.k + p.w) = t.2.2 ∧
    ∀ X ∈ piece p t.1, initial π X.card = X

def orderChance (p : Block) (t : Path.Pick p) (π : Equiv.Perm (Fin p.f)) :=
  Path.chance p t * Block.point (orderPool p t) π

theorem order_support (p : Block) (t : Path.Pick p) (π : Equiv.Perm (Fin p.f))
    (h : 0 < orderChance p t π) :
    initial π p.k = t.2.1 ∧ initial π (p.k + p.w) = t.2.2 ∧
      ∀ X ∈ piece p t.1, initial π X.card = X := by
  have hπ : π ∈ orderPool p t := by
    by_contra hp
    simp [orderChance,Block.point,hp] at h
  rw [orderPool, mem_filter] at hπ
  exact hπ.2

/-- A uniform completion can be sampled without changing any pick mass. -/
theorem order_marginal (p : Block) (t : Path.Pick p) :
    (∑ π, orderChance p t π) = Path.chance p t := by
  by_cases h : 0 < Path.chance p t
  · obtain ⟨π,hπ⟩ := positive_pick p t h
    have hn : (orderPool p t).Nonempty := by
      rw [orderPool]
      exact ⟨π,mem_filter.mpr ⟨mem_univ _,hπ⟩⟩
    have ht := Path.point_draw (orderPool p t) (fun _ => 1)
    simp only [mul_one,draw_const hn] at ht
    unfold orderChance
    rw [← mul_sum, ht, mul_one]
  · have hz := le_antisymm (le_of_not_gt h) (Path.chance_nonneg p t)
    simp [orderChance,hz]

theorem order_total (p : Block) : ∑ t, ∑ π, orderChance p t π = 1 := by
  simp_rw [order_marginal]
  exact Path.total p

#print axioms order_support
#print axioms order_marginal
#print axioms order_total

end Dasef.Chains
