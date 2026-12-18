import BalanceCover
import PrefixPay

/-! A cover of all words covers every flag. Encode a site by the number
of initial sets of the flag which omit it. -/
noncomputable section
namespace Dasef.Balance
open Finset Words Corner

variable {n r : ℕ} (f : Fin r → Finset (Fin n))

def encode : Word n r := fun u =>
  ⟨(univ.filter fun i => u ∉ f i).card, Nat.lt_succ_of_le
    ((card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_fin]))⟩

theorem flag_encode (hf : Monotone f) : flag (encode f) = f := by
  funext i
  ext u
  rw [mem_flag]
  change (univ.filter fun j => u ∉ f j).card ≤ i.val ↔ u ∈ f i
  constructor
  · intro h
    by_contra hn
    have hs : Iic i ⊆ univ.filter (fun j => u ∉ f j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,fun hu => hn (hf (mem_Iic.mp hj) hu)⟩
    have hl := (card_le_card hs).trans h
    rw [Fin.card_Iic] at hl
    omega
  · intro h
    have hs : univ.filter (fun j => u ∉ f j) ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun hij => (mem_filter.mp hj).2 (hf hij h))
    exact (card_le_card hs).trans_eq (Fin.card_Iio i)

theorem flags_of_words (P : Finset (Equiv.Perm (Fin n)))
    (cover : ∀ x : Word n r, ∃ σ ∈ P, Prefix.covers σ x) (hf : Monotone f) :
    ∃ σ ∈ P, ∀ i u, u ∈ f i ↔ (σ u).val < (f i).card := by
  obtain ⟨σ,hσ,h⟩ := cover (encode f)
  refine ⟨σ,hσ,fun i u => ?_⟩
  have he := congrFun (flag_encode f hf) i
  rw [← he,mem_flag,card_flag]
  exact h i u

#print axioms flag_encode
#print axioms flags_of_words
end Dasef.Balance
