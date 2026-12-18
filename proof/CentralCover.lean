import CentralBill
import PrefixCentral

/-! Real permutations for the exceptional part of the grid. Every tile
left to the probabilistic argument has a regular physical representative.
A proposed family of permutations for those tiles can be combined with
this exceptional family by union. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

variable (F : ∀ t, Family p t)

def live (b : Tile F) : Prop :=
  ¬ reject F b ∧ ∃ x, member F b x ∧ x ∉ exceptions p.s

def hits (P : Finset (Equiv.Perm (Fin n))) (x : Word n r) :=
  ∃ π ∈ P, Prefix.covers π x

def extendsGrid (P : Finset (Equiv.Perm (Fin n))) :=
  ∀ x, GridWord p x → hits P x ∨ ∃ b, live F b ∧ member F b x ∧ x ∉ exceptions p.s

theorem supplement (hl : 0 < length T K n) :
    ∃ P : Finset (Equiv.Perm (Fin n)), (P.card:ℝ) ≤ 3*ε*p.s.M ∧ extendsGrid F P := by
  obtain ⟨U,hu,hword⟩ := Prefix.pay_words (exceptions p.s)
  obtain ⟨V,hv,htile⟩ := Prefix.charge F (charged F)
  refine ⟨U ∪ V,?_,?_⟩
  · refine le_trans ?_ (budget F)
    exact_mod_cast (card_union_le U V).trans (Nat.add_le_add hu hv)
  intro x hg
  by_cases hx : x ∈ exceptions p.s
  · obtain ⟨π,hπ,h⟩ := hword x hx
    exact Or.inl ⟨π,mem_union_left _ hπ,h⟩
  obtain ⟨b,hb,_⟩ := covers F hl x hg hx
  by_cases hr : reject F b
  · obtain ⟨π,hπ,h⟩ := htile b (mem_filter.mpr ⟨mem_univ _,hr⟩)
    exact Or.inl ⟨π,mem_union_right _ hπ,h x hb⟩
  exact Or.inr ⟨b,⟨hr,x,hb,hx⟩,hb,hx⟩

def serves (Q : Finset (Equiv.Perm (Fin n))) :=
  ∀ b, live F b → ∃ π ∈ Q, ∀ x, member F b x → Prefix.covers π x

theorem combine {P Q : Finset (Equiv.Perm (Fin n))}
    (hP : extendsGrid F P) (hQ : serves F Q) :
    (P ∪ Q).card ≤ P.card + Q.card ∧ ∀ x, GridWord p x → hits (P ∪ Q) x := by
  refine ⟨card_union_le _ _,?_⟩
  intro x hx
  rcases hP x hx with ⟨π,hπ,h⟩ | ⟨b,hl,h,_⟩
  · exact ⟨π,mem_union_left _ hπ,h⟩
  obtain ⟨π,hπ,hw⟩ := hQ b hl
  exact ⟨π,mem_union_right _ hπ,hw x h⟩

#print axioms supplement
#print axioms combine
end Dasef.Central
