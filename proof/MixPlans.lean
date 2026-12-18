import MixMasked
import MixWeights

/-! Conditional schedules in the exact product type used for averaging.
Only the pinned components can affect a current block. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction Packing Projection Realization Words
open scoped Classical
attribute [local instance] activeFinite moveFinite

variable {r K : ℕ} {C G A Ω : Type} [Fintype C] [Fintype G] [DecidableEq G] [Fintype Ω]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)
  (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)
  (fixed : Fin r → Equiv.Perm (Fin r))

abbrev State := Active cls hc t × Free pinned cls hc t × (Index r K → Equiv.Perm (Fin r))

theorem schedule_total (hB : r*K ≤ Fintype.card G) :
    ∑ a, uniformWeight (State cls hc t pinned) a = 1 := by
  obtain ⟨p⟩ := exists_active cls hc t
  obtain ⟨b⟩ := room cls hc t pinned hB
  exact uniform_total ⟨(p,b,fun _ => Equiv.refl _)⟩

def plans (a : State cls hc t pinned) :=
  plan cls (synced cls hc t a.1) (now cls hc t) hc
    (keep t fixed a.2.2) region target pinned a.2.1

omit [Fintype G] [DecidableEq G] [Fintype Ω] in
theorem present (a : State cls hc t pinned) (j : Fin r) :
    (plans cls hc t pinned region target fixed a).block (j,t j) =
    (pinned (cls j), fixed (leader cls hc (cls j)) (position cls j)) := by
  let τ := synced cls hc t a.1
  have hs : slot cls τ (now cls hc t) (j,t j) = .inl (cls j) :=
    (slot_iff cls τ (now cls hc t) (j,t j) (cls j)).mpr ⟨rfl,aligned cls hc t a.1 j⟩
  have hi (c : C) : τ (leader cls hc c) = Equiv.refl _ := identity cls hc a.1.val c
  unfold plans
  rw [assigned,hs]
  change (pinned (cls j), order cls τ hc (keep t fixed a.2.2)
    (cls j,τ j (t j)) (position cls j)) = _
  have hj : τ j (t j) = now cls hc t (cls j) := aligned cls hc t a.1 j
  simp only [hj,order,hi,Equiv.refl_symm,Equiv.refl_apply,keep,now,ite_true]

omit [Fintype G] [DecidableEq G] in
theorem fixed_product (w : ℕ) (l : Fin r → ℕ)
    (h : ∀ a, valid (plans cls hc t pinned region target fixed a) t w l)
    (a b : State cls hc t pinned) :
    currentProduct (plans cls hc t pinned region target fixed a) t w l (h a) =
      currentProduct (plans cls hc t pinned region target fixed b) t w l (h b) := by
  exact currentProduct_eq _ _ _ _ _ _ _ rfl rfl rfl (fun j =>
    (present cls hc t pinned region target fixed a j).trans
      (present cls hc t pinned region target fixed b j).symm)

#print axioms schedule_total
#print axioms present
#print axioms fixed_product
end Dasef.Mix
