import JointProgress
import JointNest

/-! A positive draw determines a single permutation for all words
hit at any cell and any permitted offset of the same plan. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner
open scoped Classical
variable {n r K N : ℕ} {G R A : Type} [DecidableEq A] [AddCommGroup A] [Fintype A]

theorem one_order (d : Plan (Fin n) (Index r K) G R A r) (hcut : ∀ i, d.cut i = i.1)
    (w : ℕ) (ω : Orient.Entries (Fin n) G R r N) (s : Index r K → Fin N)
    (H : Fin r → Fin K → A) (q : Run d w ω s) (hq : 0 < density d w ω s q) :
    ∃ π, ∀ (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ),
      (∀ j, l j ≤ w) → Hit d t w l ω s H x q → Prefix.covers π x := by
  let Y := {a : Word n r × (Fin r → Fin K) × (Fin r → ℕ) //
    (∀ j, a.2.2 j ≤ w) ∧ Hit d a.2.1 w a.2.2 ω s H a.1 q}
  obtain ⟨π,hπ⟩ := nest d hcut (fun a : Y => a.val.1)
    (fun a => a.property.2.fits) (fun a => a.val.2.1) (fun a => a.val.2.2)
    (fun a b => nested_views d _ w _ ω s H a.property.1 b.property.1 hq a.property.2 b.property.2)
  exact ⟨π,fun x t l hl hx => hπ ⟨(x,t,l),hl,hx⟩⟩

#print axioms one_order
end Dasef.Joint
