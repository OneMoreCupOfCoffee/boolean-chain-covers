import Mix

/-! The aggregate displacement in the raw likelihood calculation is
independent of all bijections and of the assignment of group IDs. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Realization Projection Words Packing
open scoped Classical

variable {r K : ℕ} {C P : Type}

def delta (w : ℕ) (j : Fin r) (c : Letter r) : ℤ :=
  (if c = right j then (w : ℤ) else 0) - (if c = left j then (w : ℤ) else 0)

def total (t : Fin r → Fin K) (w : ℕ) : Letter r → ℤ :=
  ∑ j, (t j).val • delta w j

theorem delta_sum (w : ℕ) (j : Fin r) : ∑ c, delta w j c = 0 := by
  simp [delta, sum_sub_distrib]

theorem delta_op (w : ℕ) (j : Fin r) :
    Ratios.Describes (delta w j) (some (left j, right j, w)) := by
  exact ⟨distinct j, by simp [delta, distinct j], by simp [delta,(distinct j).symm],
    fun c h₁ h₂ => by simp [delta,h₁,h₂]⟩

variable [Fintype C] (cls : Fin r → C) (sync : P → Fin r → Equiv.Perm (Fin K))
  (pinT : C → Fin K) (t : Fin r → Fin K)

def increment (w : ℕ) (p : P) (m : Σ s, move cls sync pinT t p s) :=
  delta w (index cls (sync p) pinT t m).1

theorem zero_sum (w : ℕ) (p : P) (m : Σ s, move cls sync pinT t p s) :
    ∑ c, increment cls sync pinT t w p m c = 0 :=
  delta_sum _ _

theorem describes (w : ℕ) (p : P) (m : Σ s, move cls sync pinT t p s) :
    Ratios.Describes (increment cls sync pinT t w p m) (some (op cls sync pinT t w p m)) :=
  delta_op _ _

theorem common (ht : ∀ p j, sync p j (t j) = pinT (cls j)) (w : ℕ) (p : P) :
    ∑ m, increment cls sync pinT t w p m = total t w := by
  let early := univ.filter (fun i : Index r K => i.2 < t i.1)
  refine Eq.trans (b := ∑ i ∈ early, delta w i.1) ?_ ?_
  · refine sum_bij (fun m _ => index cls (sync p) pinT t m) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m _
      exact mem_filter.mpr ⟨mem_univ _,m.2.property.1⟩
    · exact fun _ _ _ _ he => inj _ _ _ _ he
    · intro i hi
      have hl := (mem_filter.mp hi).2
      have hn : sync p i.1 i.2 ≠ pinT (cls i.1) := by
        rw [← ht p]
        exact fun he => hl.ne ((sync p i.1).injective he)
      obtain ⟨s,hs⟩ := free_slot cls (sync p) pinT i hn
      exact ⟨⟨s,⟨i,hl,hs⟩⟩, mem_univ _, rfl⟩
  · unfold early total
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    change (∑ b, if b < t j then delta w j else 0) = _
    have he : univ.filter (fun b => b < t j) = Iio (t j) := by ext; simp
    rw [← sum_filter, he, sum_const, Fin.card_Iio]

#print axioms delta_sum
#print axioms delta_op
#print axioms zero_sum
#print axioms describes
#print axioms common
end Dasef.Mix
