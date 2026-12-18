import CornerGroup

/-! Enumerate the actual adjacent-letter sites in each chosen physical block.
All remaining positions are indexed by the complement of their joint image. -/
noncomputable section
namespace Dasef.Hull
open Finset Corner Words Chains
open scoped Classical

variable {r n K : ℕ} {X A : Type} (reg : LayoutMap n r K A)

theorem same_block {j k : Query r K} {z : Fin n} (hj : z ∈ pool reg j) (hk : z ∈ pool reg k) :
    j.1 = k.1 :=
  Sum.inl.inj (Sum.inr.inj (((mem_filter.mp hj).2).symm.trans (mem_filter.mp hk).2))

variable (rule : Word n r → Fin r → Query r K)
    (hi : ∀ u, Function.Injective (fun i => (rule u i).1))
    (x : X → Word n r) (B : X → Fin r → Band)

def active (a : X) (i : Fin r) : Finset (Fin n) :=
  univ.filter fun k => k ∈ pool reg (rule (x a) i) ∧
    (x a k = left i ∨ x a k = right i)

variable (hf : ∀ a i, (B a i).f = (active reg rule x a i).card)

def label (a : X) (i : Fin r) :
    Fin (B a i).f ≃ ↥(active reg rule x a i) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hf a i).symm)).symm

theorem marked (a : X) (i : Fin r) (k : Fin (B a i).f) :
    let z := (label reg rule x B hf a i k).val
    z ∈ pool reg (rule (x a) i) ∧ (x a z = left i ∨ x a z = right i) :=
  (mem_filter.mp (label reg rule x B hf a i k).property).2

def anchor (a : X) : Free (B a) ↪ Fin n where
  toFun y := (label reg rule x B hf a y.1 y.2).val
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    change (label reg rule x B hf a i k).val = (label reg rule x B hf a j l).val at he
    have h₁ := (marked reg rule x B hf a i k).1
    rw [he] at h₁
    have hij : i = j := hi (x a) (same_block reg h₁ (marked reg rule x B hf a j l).1)
    subst j
    have hkl := (label reg rule x B hf a i).injective (Subtype.ext he)
    rw [hkl]

def fixed (a : X) := Fintype.card (Pinned.Free (anchor reg rule hi x B hf a))

def hidden (a : X) :
    Fin (fixed reg rule hi x B hf a) ≃ Pinned.Free (anchor reg rule hi x B hf a) :=
  (Fintype.equivFin _).symm

def positions (a : X) :
    Free (B a) ⊕ Fin (fixed reg rule hi x B hf a) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) (hidden reg rule hi x B hf a)).trans
    (Restriction.split (anchor reg rule hi x B hf a))

theorem occupied (a : X) (i j : Fin r) (k : Fin (B a j).f) :
    positions reg rule hi x B hf a (.inl ⟨j,k⟩) ∈ pool reg (rule (x a) i) ↔ i = j := by
  have hj := (marked reg rule x B hf a j k).1
  constructor
  · intro h
    exact hi (x a) (same_block reg h hj)
  · rintro rfl
    exact hj

theorem excluded (a : X) (i : Fin r) (z : Fin (fixed reg rule hi x B hf a))
    (h : positions reg rule hi x B hf a (.inr z) ∈ pool reg (rule (x a) i)) :
    x a (hidden reg rule hi x B hf a z).val ≠ left i ∧
    x a (hidden reg rule hi x B hf a z).val ≠ right i := by
  let y := hidden reg rule hi x B hf a z
  have hp : ¬ (x a y.val = left i ∨ x a y.val = right i) := by
    intro hc
    have hy : y.val ∈ active reg rule x a i := mem_filter.mpr ⟨mem_univ _,h,hc⟩
    obtain ⟨k,hk⟩ := (label reg rule x B hf a i).surjective ⟨y.val,hy⟩
    exact y.property ⟨⟨i,k⟩,congrArg Subtype.val hk⟩
  exact not_or.mp hp

def frame : Frame B (pool reg) where
  fixed := fixed reg rule hi x B hf
  atSite a := (positions reg rule hi x B hf a).symm
  frozen a z := x a (hidden reg rule hi x B hf a z).val
  block a := rule (x a)
  occupies := occupied reg rule hi x B hf
  avoids := excluded reg rule hi x B hf

theorem block (a : X) : (frame reg rule hi x B hf).block a = rule (x a) := rfl

#print axioms same_block
#print axioms marked
#print axioms occupied
#print axioms excluded
#print axioms block
end Dasef.Hull
