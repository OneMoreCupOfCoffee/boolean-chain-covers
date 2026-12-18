import JointEvent

/-! Positive mass gives an actual order realizing every requested
position. Increasing the cell and then the offset gives nested cuts. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

variable [DecidableEq A] [AddCommGroup A] (H : Fin r → Fin K → A)

theorem steps_mono {u : Fin r → Fin K} {m : Fin r → ℕ}
    (hl : ∀ i, l i ≤ w) (j : Fin r)
    (h : t j < u j ∨ t j = u j ∧ l j ≤ m j) (b : Fin K) :
    prior t w l (j,b) ≤ prior u w m (j,b) := by
  have := hl j
  simp only [prior,BandShift.offset]
  split_ifs <;> omega

theorem marker_mono {u : Fin r → Fin K} (j : Fin r) (a : A) (h : t j ≤ u j) :
    pre H t (j,a) ≤ pre H u (j,a) := by
  exact card_le_card (filter_subset_filter _ (range_mono h))

theorem order_mono {n a b : ℕ} (π : Equiv.Perm (Fin n)) (h : a ≤ b) :
    Chains.initial π a ⊆ Chains.initial π b := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩,rfl⟩

variable [Fintype A] {x : Ω → Letter r} {q : Run d w ω s}

theorem follows (hl : ∀ i, l i ≤ w) (hq : 0 < density d w ω s q)
    (ht : Hit d t w l ω s H x q) (i : Index r K) :
    Chains.initial (q.2.2 i) ((selected d i).card + prior t w l i) = mainView d x i := by
  have hw : 0 < weight (startBlocks d w ω s) q.2 :=
    pos_of_mul_pos_right hq (JointMark.mass_nonneg q.1)
  have hh := ht.size i
  rw [← hh]
  apply forced (startBlocks d w ω s) t (mainView d x) q.2 hw ht.blocks
  intro h
  rw [start_k,start_w d w ω s ht.ready]
  change (selected d i).card ≤ (mainView d x i).card ∧
    (mainView d x i).card ≤ (selected d i).card + w
  rw [hh]
  simp only [prior,BandShift.offset,h,lt_self_iff_false,↓reduceIte,zero_add]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (hl _) _⟩

theorem nested_views {y : Ω → Letter r} {u : Fin r → Fin K} {m : Fin r → ℕ}
    (hl : ∀ i, l i ≤ w) (hm : ∀ i, m i ≤ w)
    (hq : 0 < density d w ω s q)
    (hx : Hit d t w l ω s H x q) (hy : Hit d u w m ω s H y q)
    (j : Fin r) (he : t j < u j ∨ t j = u j ∧ l j ≤ m j) :
    (∀ b, mainView d x (j,b) ⊆ mainView d y (j,b)) ∧
      ∀ a, markView d x (j,a) ⊆ markView d y (j,a) := by
  constructor
  · intro b
    rw [← follows d t w l ω s H hl hq hx,← follows d u w m ω s H hm hq hy]
    exact order_mono _ (Nat.add_le_add_left (steps_mono t w l hl j he b) _)
  intro a
  rw [← (hx.markers (j,a)).2,← (hy.markers (j,a)).2]
  exact JointMark.mono _ _ (marker_mono t H j a (by omega))

#print axioms steps_mono
#print axioms marker_mono
#print axioms order_mono
#print axioms follows
#print axioms nested_views
end Dasef.Joint
