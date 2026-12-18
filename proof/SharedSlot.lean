import MixHistory

/-! A single injection on all class-band pairs can be exposed at
any chosen cell. The complement requires no new draw. -/
noncomputable section
namespace Dasef.Shared
open Layout Schedule Restriction
open scoped Classical

variable {C G : Type} {r K : ℕ} [Fintype C] (cls : Fin r → C)
  (hc : Function.Surjective cls) (t : Fin r → Fin K)

def exposeAt {Z : Type} (v : C → Z) (G : Type) :
    ((C × Z) ↪ G) ≃ (Slot v ↪ G) :=
  Equiv.embeddingCongr (Restriction.split (pin v)).symm (Equiv.refl G)

theorem split_slot {Z : Type} (v : C → Z) (a : C × Z ↪ G)
    (u : Fin r → Equiv.Perm Z) (i : Fin r × Z) :
    exposeAt v G a (slot cls u v i) = a (cls i.1,u i.1 i.2) := by
  let e := Restriction.split (pin v)
  exact congrArg a (e.apply_symm_apply (cls i.1,u i.1 i.2))

def expose (G : Type) := exposeAt (Mix.now cls hc t) G

theorem present (a : C × Fin K ↪ G) (c : C) :
    expose cls hc t G a (.inl c) = a (c,Mix.now cls hc t c) := rfl

theorem at_slot (a : C × Fin K ↪ G) (u : Mix.Table cls hc K) (i : Fin r × Fin K) :
    expose cls hc t G a (slot cls (Mix.extend cls hc u) (Mix.now cls hc t) i) =
      a (cls i.1,Mix.extend cls hc u i.1 i.2) :=
  split_slot cls (Mix.now cls hc t) a (Mix.extend cls hc u) i

theorem restored (a : C × Fin K ↪ G) (pinned : C ↪ G)
    (ha : ∀ c, expose cls hc t G a (.inl c) = pinned c)
    (u : Mix.Table cls hc K) (i : Fin r × Fin K) :
    Pinned.extend pinned (Pinned.restrict pinned ⟨expose cls hc t G a,ha⟩)
      (slot cls (Mix.extend cls hc u) (Mix.now cls hc t) i) =
      a (cls i.1,Mix.extend cls hc u i.1 i.2) := by
  have h : Pinned.extend pinned (Pinned.restrict pinned ⟨expose cls hc t G a,ha⟩) =
      expose cls hc t G a := by
    ext s
    cases s with
    | inl c => exact (ha c).symm
    | inr x => rfl
  rw [h,at_slot]

#print axioms split_slot
#print axioms present
#print axioms at_slot
#print axioms restored
end Dasef.Shared
