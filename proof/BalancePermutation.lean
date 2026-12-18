import BalanceCover
import PrefixPay

/-! Specialize the lower bound to the same site-to-position convention
used for simultaneous tile payments. -/
noncomputable section
namespace Dasef.Balance
open Finset Words Corner
open scoped Classical

variable {r n : ℕ} (π : Equiv.Perm (Fin n))

def prefixes : Finset (Finset (Fin n)) :=
  univ.filter fun s => ∀ u, u ∈ s ↔ (π u).val < s.card

theorem prefixes_nested : nested (prefixes π) := by
  intro s hs t ht
  have h (a b) (ha : a ∈ prefixes π) (hb : b ∈ prefixes π) (h : a.card ≤ b.card) :
      a ⊆ b := by
    intro u hu
    exact ((mem_filter.mp hb).2 u).mpr ((((mem_filter.mp ha).2 u).mp hu).trans_le h)
  exact (le_total s.card t.card).imp (h s t hs ht) (h t s ht hs)

theorem flag_prefix (x : Word n r) (h : Prefix.covers π x) (i : Fin r) :
    flag x i ∈ prefixes π := by
  refine mem_filter.mpr ⟨mem_univ _,fun u => ?_⟩
  rw [mem_flag,card_flag]
  exact h i u

theorem permutation_lower (hn : r+1 ≤ n) (P : Finset (Equiv.Perm (Fin n)))
    (cover : ∀ f : Fin r → Finset (Fin n), StrictMono f →
      (∀ i, (f i).Nonempty ∧ f i ≠ univ) →
      ∃ σ ∈ P, ∀ i u, u ∈ f i ↔ (σ u).val < (f i).card) :
    coefficient r n ≤ P.card := by
  refine (lower_bound hn (P.image prefixes) ?_ ?_).trans card_image_le
  · intro C hC
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hC
    exact prefixes_nested σ
  · intro f hf hi
    obtain ⟨σ,hσ,h⟩ := cover f hf hi
    exact ⟨prefixes σ,mem_image_of_mem _ hσ,fun i => mem_filter.mpr ⟨mem_univ _,h i⟩⟩

/-- The word covering statement does not require nonempty parts. -/
theorem word_lower (P : Finset (Equiv.Perm (Fin n)))
    (cover : ∀ x : Word n r, ∃ σ ∈ P, Prefix.covers σ x) :
    coefficient r n ≤ P.card := by
  obtain ⟨m,hm,he⟩ := (maximum r n).2.2
  have hv : Nat.multinomial univ m = coefficient r n := by exact_mod_cast he
  let pick : Conditional.Row n m → ↥P := fun x =>
    ⟨(cover x.val).choose,(cover x.val).choose_spec.1⟩
  have hp (x : Conditional.Row n m) : ∀ i, flag x.val i ∈ prefixes (pick x).val :=
    flag_prefix _ _ (cover x.val).choose_spec.2
  have hi : Function.Injective pick := by
    intro x y h
    exact Subtype.ext (one_per_layer (prefixes_nested (pick y).val) x.val y.val
      (x.property.trans y.property.symm) (by rw [← h]; exact hp x) (hp y))
  have h := Fintype.card_le_of_injective pick hi
  rw [layer_size m hm,hv,Fintype.card_coe] at h
  exact h

#print axioms prefixes_nested
#print axioms flag_prefix
#print axioms permutation_lower
#print axioms word_lower
end Dasef.Balance
