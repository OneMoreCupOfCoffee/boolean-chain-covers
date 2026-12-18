import MixAverage

/-! A draw contains full permutation and seed tables plus the
unconditioned synchronization, injection and current component draws. -/
noncomputable section
namespace Dasef.Decode
open Layout Realization PhysicalAverage
open scoped Classical

abbrev Extra (r K : ℕ) (S : Type) :=
  (Index r K → Equiv.Perm (Fin r)) × Seeds r K S

variable {r K : ℕ} {C G S : Type}
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)
  (pinned : C ↪ G) (rest : Fin r → Equiv.Perm (Fin r) × S)

abbrev Draw (G S : Type) :=
  Extra r K S × Mix.Full cls hc t (Equiv.Perm (Fin r) × S) G

def accepts (z : Draw cls hc t G S) : Prop :=
  Mix.agree cls hc t z.2.1 ∧ (∀ c, z.2.2.1 (.inl c) = pinned c) ∧ z.2.2.2 = rest

def liftTest (F : Mix.State cls hc t pinned → Seeds r K S → ℝ)
    (e : Extra r K S) (u : Mix.Table cls hc K) (b : Mix.Free pinned cls hc t) :=
  if h : Mix.agree cls hc t u then F (⟨u,h⟩,b,e.1) e.2 else 0

variable [Fintype C] [DecidableEq G] [DecidableEq S]

def masked (F : Mix.State cls hc t pinned → Seeds r K S → ℝ)
    (z : Draw cls hc t G S) :=
  Mix.masked pinned rest cls hc t (liftTest cls hc t pinned F z.1) z.2

theorem masked_eq (F : Mix.State cls hc t pinned → Seeds r K S → ℝ)
    (z : Draw cls hc t G S) :
    masked cls hc t pinned rest F z =
      if h : accepts cls hc t pinned rest z then
        F (⟨z.2.1,h.1⟩,Pinned.restrict pinned ⟨z.2.2.1,h.2.1⟩,z.1.1) z.1.2
      else 0 := by
  by_cases ha : Mix.agree cls hc t z.2.1
  · by_cases hb : ∀ c, z.2.2.1 (.inl c) = pinned c
    · by_cases hr : z.2.2.2 = rest <;>
        simp [masked,Mix.masked,Mix.recover,liftTest,accepts,ha,hb,hr]
    · simp [masked,Mix.masked,Mix.recover,accepts,ha,hb]
  · have no : ¬accepts cls hc t pinned rest z := fun hz => ha hz.1
    rw [masked,Mix.masked,ite_eq_right ha,dite_eq_right no]

theorem masked_extend (F : Mix.State cls hc t pinned → Seeds r K S → ℝ)
    (a : Mix.State cls hc t pinned) (s : Seeds r K S) :
    masked cls hc t pinned rest F ((a.2.2,s),a.1.val,Pinned.extend pinned a.2.1,rest) =
      F a s := by
  have hz : accepts cls hc t pinned rest ((a.2.2,s),a.1.val,Pinned.extend pinned a.2.1,rest) :=
    ⟨a.1.property,Pinned.extend_left _ _,rfl⟩
  rw [masked_eq,dite_eq_left hz]
  rfl

#print axioms masked_eq
#print axioms masked_extend
end Dasef.Decode
