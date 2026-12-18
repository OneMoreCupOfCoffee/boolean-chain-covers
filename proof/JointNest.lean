import JointNestCut
import JointNestCover

/-! A common permutation for compatible words whose two families of local
views grow in lexicographic order (cell coordinate, position within cell).
The family need not be finite, and the orders can differ across cuts. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner

variable {n r K : ℕ} {G R A Y : Type} (d : Plan (Fin n) (Index r K) G R A r)
  (hc : ∀ i, d.cut i = i.1) (y : Y → Word n r)
  (hy : ∀ a, Compatible d (y a))
  (ht : Y → Fin r → Fin K) (hl : Y → Fin r → ℕ)
  (h : ∀ a b j, (ht a j < ht b j ∨ ht a j = ht b j ∧ hl a j ≤ hl b j) →
    (∀ k, mainView d (y a) (j,k) ⊆ mainView d (y b) (j,k)) ∧
    ∀ z, markView d (y a) (j,z) ⊆ markView d (y b) (j,z))

include hy h in
theorem same_cell (a b : Y) (htab : ht a = ht b) (hlab : hl a = hl b) :
    y a = y b := by
  apply view_unique d (hy a) (hy b)
  · funext ⟨j,k⟩
    exact Finset.Subset.antisymm
      ((h a b j (.inr ⟨congrFun htab j, (congrFun hlab j).le⟩)).1 k)
      ((h b a j (.inr ⟨congrFun htab.symm j, (congrFun hlab.symm j).le⟩)).1 k)
  · funext ⟨j,z⟩
    exact Finset.Subset.antisymm
      ((h a b j (.inr ⟨congrFun htab j, (congrFun hlab j).le⟩)).2 z)
      ((h b a j (.inr ⟨congrFun htab.symm j, (congrFun hlab.symm j).le⟩)).2 z)

include hc hy h

theorem nested (a b : Y) (i j : Fin r) :
    Prefix.cut (y a) i ⊆ Prefix.cut (y b) j ∨ Prefix.cut (y b) j ⊆ Prefix.cut (y a) i := by
  rcases lt_trichotomy i j with hij|hij|hij
  · exact Or.inl (cut_forward d hc (hy a) (hy b) hij.le (fun he => (hij.ne he).elim))
  · subst j
    rcases lt_trichotomy (ht a i) (ht b i) with ha|ha|ha
    · exact Or.inl (cut_forward d hc (hy a) (hy b) le_rfl (fun _ => h a b i (.inl ha)))
    · rcases le_total (hl a i) (hl b i) with hm|hm
      · exact Or.inl (cut_forward d hc (hy a) (hy b) le_rfl (fun _ => h a b i (.inr ⟨ha,hm⟩)))
      · exact Or.inr (cut_forward d hc (hy b) (hy a) le_rfl (fun _ => h b a i (.inr ⟨ha.symm,hm⟩)))
    · exact Or.inr (cut_forward d hc (hy b) (hy a) le_rfl (fun _ => h b a i (.inl ha)))
  · exact Or.inr (cut_forward d hc (hy b) (hy a) hij.le (fun he => (hij.ne he).elim))

theorem nest : ∃ π, ∀ a, Prefix.covers π (y a) :=
  Prefix.common y (nested d hc y hy ht hl h)

theorem nest_unique (a b : Y)
    (hr : ∀ i, Fibre.initial (Layers.tally (y a)) i = Fibre.initial (Layers.tally (y b)) i) :
    y a = y b := by
  obtain ⟨π,hπ⟩ := nest d hc y hy ht hl h
  exact covered_unique (hπ a) (hπ b) hr

#print axioms same_cell
#print axioms nested
#print axioms nest
#print axioms nest_unique
end Dasef.Joint
