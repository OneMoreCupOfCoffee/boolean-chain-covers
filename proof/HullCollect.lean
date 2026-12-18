import Hull

/-! Use the image of the word mask as the finite index of skeletons.
Choose initial bands at a witnessing word in each fiber. -/
noncomputable section
namespace Dasef.Hull
open Finset Corner Words Chains
open scoped Classical

variable {n r K : ℕ} {A : Type} (reg : LayoutMap n r K A)
    (rule : Word n r → Fin r → Query r K)
    (hi : ∀ u, Function.Injective (fun i => (rule u i).1))
    (hstab : ∀ u v, (∀ k, (∀ j, k ∉ pool reg j) → u k = v k) → rule u = rule v)

include hi hstab in
theorem collect (Good : Word n r → Prop) {property : Word n r → Fin r → Band → Prop}
    (bands : ∀ u, Good u → ∀ i, ∃ b : Band, b.f =
      (univ.filter fun k => k ∈ pool reg (rule u i) ∧ (u k = left i ∨ u k = right i)).card ∧
      property u i b) :
    ∃ (X : Type) (_ : Fintype X) (B : X → Fin r → Band) (d : Frame B (pool reg))
      (L : d.Labeling) (x : X → Word n r),
      L.rule = rule ∧ (∀ a, Good (x a)) ∧ (∀ a i, property (x a) i (B a i)) ∧
      (∀ a, d.block a = rule (x a)) ∧ (∀ a, ∃ p, d.fill a p = x a) ∧
      ∀ u, Good u → ∃ a p, d.fill a p = u := by
  let mask := fun u => Frame.mask (S := pool reg) (rule u) u
  let X := {v : Word n r // ∃ u, Good u ∧ mask u = v}
  let x := fun a : X => a.property.choose
  have hx (a : X) : Good (x a) ∧ mask (x a) = a.val := a.property.choose_spec
  let B := fun (a : X) (i : Fin r) => (bands (x a) (hx a).1 i).choose
  have hb (a : X) (i : Fin r) := (bands (x a) (hx a).1 i).choose_spec
  have huniq : Function.Injective (fun a => mask (x a)) := by
    intro a b he
    exact Subtype.ext ((hx a).2.symm.trans (he.trans (hx b).2))
  obtain ⟨d,⟨L,hL⟩,hblock,hbase,hfill⟩ :=
    build reg rule hi hstab x B (fun a i => (hb a i).1) huniq
  refine ⟨X,inferInstance,B,d,L,x,hL,fun a => (hx a).1,fun a i => (hb a i).2,hblock,hfill,?_⟩
  intro u hu
  let a : X := ⟨mask u,u,hu,rfl⟩
  refine ⟨a,(member_iff d L a u).mp ?_⟩
  rw [hL,hbase]
  exact (hx a).2.symm

#print axioms collect
end Dasef.Hull
