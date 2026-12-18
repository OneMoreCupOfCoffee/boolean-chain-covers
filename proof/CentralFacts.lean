import CornerGroup
import HullRead
import SafeBand

/-! Transfer physical block counts and the earlier statistic from
the canonical base to an arbitrary filling, including non-corners. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Layout
open scoped Classical

variable {X A : Type} {r K n : ℕ} {reg : LayoutMap n r K A}
    {B : X → Fin r → Band} (d : Frame B (pool reg))
    (a : X) (z : ∀ i, Finset (Fin (B a i).f))

theorem active_count (i : Fin r) :
    (B a i).f = (univ.filter fun k => k ∈ pool reg (d.block a i) ∧
      (d.fill a z k = left i ∨ d.fill a z k = right i)).card := by
  have h : (univ : Finset (Fin (B a i).f)).card = (B a i).f := by simp
  refine h.symm.trans ?_
  refine card_bij (fun k _ => (d.atSite a).symm (.inl ⟨i,k⟩)) ?_ ?_ ?_
  · intro k _
    refine mem_filter.mpr ⟨mem_univ _, (d.occupies a i i k).mpr rfl,?_⟩
    rw [d.on_free]
    unfold chooseLetter
    split <;> simp
  · intro k _ l _ he
    have he' := Sum.inl.inj ((d.atSite a).symm.injective he)
    simpa using he'
  · intro y hy
    obtain ⟨hp,he⟩ := (mem_filter.mp hy).2
    obtain ⟨⟨j,k⟩|u,rfl⟩ := (d.atSite a).symm.surjective y
    · have hi := (d.occupies a i j k).mp hp
      subst j
      exact ⟨k,mem_univ _,rfl⟩
    · rw [d.on_fixed] at he
      exact (he.elim (d.avoids a i u hp).1 (d.avoids a i u hp).2).elim

theorem fixed (t : Fin r → Fin K) (w : ℕ) :
    likelihood reg t w (d.groups a) (d.fill a z) =
      likelihood reg t w (d.groups a) (d.base a) := by
  unfold likelihood
  apply Frame.raw_agree
  intro g i x hx
  apply d.outside a z x
  intro j hz
  have he : g.val = (d.block a j).1.1 :=
    congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (hx.symm.trans (mem_filter.mp hz).2)))
  exact g.property ⟨classes (d.groups a) j,he.symm⟩

#print axioms active_count
#print axioms fixed
end Dasef.Central
