import WordSites
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! Change of variables on a fixed word layer. Nonmatching words are
counted exactly and contribute zero to the incidence event. -/
noncomputable section
namespace Dasef.Words.Atlas
open Finset Designation
open scoped Classical
variable {Z I Ω F A : Type} {r : ℕ} {m : Z → Marker} {p : I → Block}
  [Fintype Ω] [Fintype Z] [Fintype I] [DecidableEq Z] [DecidableEq I]
  (a : Atlas Ω F r A m p)

def missed (L : Finset (Ω → Letter r)) := L.filter fun u => ¬a.matchesWord u

theorem missed_eq (L : Finset (Ω → Letter r)) :
    a.missed L = L.filter (fun u => ∀ s, a.pack s ≠ u) := by
  ext u
  simp [missed, matches_iff]

theorem restrict_sum {R : Type} [AddCommMonoid R] (L : Finset (Ω → Letter r))
    (G : State m p → R) :
    (∑ u ∈ L.filter a.matchesWord, G (a.read u)) =
      ∑ X : MarkerState m, ∑ Y : BlockState p, if a.pack (X,Y) ∈ L then G (X,Y) else 0 := by
  let V := univ.filter fun s => a.pack s ∈ L
  have eq : (∑ s ∈ V, G s) = (∑ u ∈ L.filter a.matchesWord, G (a.read u)) := by
    refine sum_bij (fun s _ => a.pack s) ?_ ?_ ?_ ?_
    · intro s hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).2, a.pack_matches s⟩
    · intro s _ t _ h
      exact a.pack_injective h
    · intro u hu
      obtain ⟨hi,hx⟩ := mem_filter.mp hu
      exact ⟨a.read u, mem_filter.mpr ⟨mem_univ _, by rwa [a.pack_read hx]⟩,a.pack_read hx⟩
    · intro s _
      rw [a.read_pack]
  rw [← eq]
  unfold V
  rw [sum_filter, Fintype.sum_prod_type]

theorem count_partition (L : Finset (Ω → Letter r)) :
    L.card = (a.missed L).card +
      ∑ X : MarkerState m, ∑ Y : BlockState p, if a.pack (X,Y) ∈ L then 1 else 0 := by
  have h := a.restrict_sum L (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [← h, add_comm, missed, card_filter_add_card_filter_not]

def kernel (u : Ω → Letter r) : ℝ :=
  if a.matchesWord u then
    (∏ z, (m z).mass ((a.read u).1 z)) * ∏ i, (p i).mass ((a.read u).2 i)
  else 0

theorem kernel_sum (L : Finset (Ω → Letter r)) :
    (∑ u ∈ L, a.kernel u) =
    ∑ X : MarkerState m, ∑ Y : BlockState p,
      if a.pack (X,Y) ∈ L then (∏ z, (m z).mass (X z)) * ∏ i, (p i).mass (Y i) else 0 := by
  unfold kernel
  rw [← sum_filter]
  exact a.restrict_sum L (fun s => (∏ z, (m z).mass (s.1 z)) * ∏ i, (p i).mass (s.2 i))

#print axioms missed_eq
#print axioms restrict_sum
#print axioms count_partition
#print axioms kernel_sum
end Dasef.Words.Atlas
