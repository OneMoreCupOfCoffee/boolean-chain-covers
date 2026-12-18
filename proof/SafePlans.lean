import SafeBand

/-! The observed-word test applies to every scheduled role at once.
The current specialization recovers the prescribed offset at every cut. -/
noncomputable section
namespace Dasef.Safe
open Corner Words Chains Finset Layout Realization
open scoped Classical

variable {r n K w : ℕ} {A : Type} {T : ℝ}

theorem prior_le (t : Fin r → Fin K) (l : Fin r → ℕ) (hl : ∀ j, l j ≤ w)
    (i : Index r K) : prior t w l i ≤ w := by
  rcases lt_trichotomy i.2 (t i.1) with hi|hi|hi
  · simp [prior,BandShift.offset,hi,hi.ne]
  · simpa [prior,BandShift.offset,hi] using hl i.1
  · simp [prior,BandShift.offset,not_lt.mpr hi.le,hi.ne']

variable (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r)

theorem physical_count (i : Index r K) (c : Letter r) :
    tally d (d.block i) c = observed d.region d.target (d.block i,d.cut i) c := by
  unfold tally observed pool
  apply congrArg Finset.card
  ext k
  simp

theorem plan (H : Safe.Ready r K n T)
    (hs : ∀ j, (pool d.region j).card = blockSize r (buckets K) n)
    (h : ∀ j, good (pool d.region j) d.target)
    (t : Fin r → Fin K) (l : Fin r → ℕ) (hl : ∀ j, l j ≤ length T K n - 1) :
    let w := length T K n - 1
    ∃ hv : valid d t w l,
      ReserveBand.Fits d t w l (fun j => band d t w l hv (j,t j)) ∧
        ∀ i, let B := band d t w l hv i
          blockSize r (buckets K) n ≤ 4*(r+1)*B.f ∧ B.f ≤ 4*B.k ∧
            4*(B.k+B.w) ≤ 3*B.f := by
  intro w
  have hh (i : Index r K) :
      let a := (selected d i).card
      let f := d.bf i
      let u := prior t w l i
      u ≤ a ∧ a-u+w ≤ f ∧ blockSize r (buckets K) n ≤ 4*(r+1)*f ∧
        f ≤ 4*(a-u) ∧ 4*(a-u+w) ≤ 3*f := by
    dsimp only
    rw [selected_tally,free_letters,physical_count,physical_count]
    let j := (d.block i,d.cut i)
    exact safety r (all_letters H d.region d.target j (hs j) (h j) _)
      (all_letters H d.region d.target j (hs j) (h j) _) H.width (prior_le t l hl i)
  have hv : valid d t w l := fun i => ⟨(hh i).1,(hh i).2.1⟩
  refine ⟨hv,?_,fun i => (hh i).2.2⟩
  intro j
  refine ⟨rfl,rfl,?_⟩
  rw [← selected_tally]
  have hle := (hv (j,t j)).1
  change _ = (selected d (j,t j)).card - prior t w l (j,t j) + l j
  simpa [prior,BandShift.offset] using (Nat.sub_add_cancel hle).symm

#print axioms prior_le
#print axioms physical_count
#print axioms plan
end Dasef.Safe
