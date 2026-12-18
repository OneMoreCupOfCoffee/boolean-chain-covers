import MixSync
import PackingMean

/-! Exact factorization of a schedule average for a joint test of the
synchronization and the group assignment. The auxiliary draws, including
off-current permutation components and seeds, can be inside the test. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction Packing
open scoped Classical

variable {C G X : Type} [Fintype C] [Fintype G] [DecidableEq G] [Fintype X]
    (pinned : C ↪ G)

def recover (F : (X ↪ Pinned.Free pinned) → ℝ) (a : C ⊕ X ↪ G) : ℝ :=
  if h : ∀ c, a (.inl c) = pinned c then F (Pinned.restrict pinned ⟨a,h⟩) else 0

omit [Fintype G] [Fintype X] in
theorem recover_extend (F : (X ↪ Pinned.Free pinned) → ℝ) (b : X ↪ Pinned.Free pinned) :
    recover pinned F (Pinned.extend pinned b) = F b := by
  rw [recover,dite_eq_left (Pinned.extend_left pinned b)]
  rfl

theorem recover_mean (F : (X ↪ Pinned.Free pinned) → ℝ) :
    mean (recover pinned F) =
    1 / ((Fintype.card G).descFactorial (Fintype.card C) : ℝ) * mean F := by
  have eq (a : C ⊕ X ↪ G) : recover pinned F a =
      if ∀ c, a (.inl c) = pinned c then recover pinned F a else 0 := by
    split
    · rfl
    · rename_i h
      exact dite_eq_right h
  have he : mean (recover pinned F) =
      mean (fun a : C ⊕ X ↪ G =>
        if ∀ c, a (.inl c) = pinned c then recover pinned F a else 0) :=
    congrArg mean (funext eq)
  rw [he,mean,← sum_filter]
  refine (Pinned.masked_average pinned (recover pinned F)).trans ?_
  simp only [recover_extend, mean]

variable {r K : ℕ} {A : Type} [Fintype A] [DecidableEq A] (rest : Fin r → A)

theorem components_mean (F : (X ↪ Pinned.Free pinned) → ℝ) :
    mean (fun z : (C ⊕ X ↪ G) × (Fin r → A) =>
      recover pinned F z.1 * (if z.2 = rest then 1 else 0)) =
    (1 / ((Fintype.card G).descFactorial (Fintype.card C) : ℝ) * mean F) *
      (1 / (Fintype.card A : ℝ)) ^ r := by
  rw [pair (recover pinned F) (fun a => if a = rest then 1 else 0),
    recover_mean, components, Fintype.card_fin]

variable (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)

abbrev Full (A G : Type) := Table cls hc K × (Slot (now cls hc t) ↪ G) × (Fin r → A)

abbrev Free := FreeSlot (now cls hc t) ↪ Pinned.Free pinned

def price (C G A : Type) [Fintype C] [Fintype G] [Fintype A] (r K : ℕ) : ℝ :=
  (1 / (K : ℝ)) ^ (r - Fintype.card C) *
    (1 / ((Fintype.card G).descFactorial (Fintype.card C) : ℝ) *
      (1 / (Fintype.card A : ℝ)) ^ r)

def masked (F : Table cls hc K → Free pinned cls hc t → ℝ) (z : Full cls hc t A G) : ℝ :=
  if agree cls hc t z.1 then
    recover pinned (F z.1) z.2.1 * (if z.2.2 = rest then 1 else 0)
  else 0

theorem full_average (F : Table cls hc K → Free pinned cls hc t → ℝ) :
    mean (masked pinned rest cls hc t F) =
      price C G A r K * mean (fun p : Active cls hc t => mean (F p.val)) := by
  let J := fun u => (1 / ((Fintype.card G).descFactorial (Fintype.card C) : ℝ) *
      mean (F u)) * (1 / (Fintype.card A : ℝ)) ^ r
  have hu (u : Table cls hc K) :
      mean (fun b => masked pinned rest cls hc t F (u,b)) =
        if agree cls hc t u then J u else 0 := by
    by_cases h : agree cls hc t u
    · simp only [masked,ite_eq_left h]
      exact components_mean pinned rest (F u)
    · simp only [masked,ite_eq_right h,mean,sum_const_zero,zero_div]
  rw [← pairs]
  simp only [hu]
  rw [masked_sync,price]
  unfold J mean
  rw [← sum_mul, ← mul_sum]
  ring

#print axioms recover_extend
#print axioms recover_mean
#print axioms components_mean
#print axioms full_average
end Dasef.Mix
