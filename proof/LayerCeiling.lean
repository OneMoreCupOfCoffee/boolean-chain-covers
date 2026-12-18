import CornerFrame
import Layers

/-! Count all physical words by their letter multiplicities. This
allows polynomially small errors to be compared with a largest layer. -/
noncomputable section
namespace Dasef.LayerCeiling
open Finset Words Layers
open scoped Classical

variable {r n : ℕ}

def tallies (r n : ℕ) := (univ : Finset (Corner.Word n r)).image tally

theorem mem_tallies (m : Letter r → ℕ) :
    m ∈ tallies r n ↔ ∑ c, m c = n := by
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact (tally_total w).trans (Fintype.card_fin _)
  · intro hm
    have hpos : 0 < (words (Fin n) m).card := by
      rw [words_card m (by rwa [Fintype.card_fin])]
      exact Nat.multinomial_pos _ _
    obtain ⟨w,hw⟩ := card_pos.mp hpos
    exact mem_image.mpr ⟨w,mem_univ _,(mem_words m w).mp hw⟩

theorem count (r n : ℕ) :
    (tallies r n).card ≤ (n+1)^(r+1) := by
  let read := fun f : Letter r → Fin (n+1) => fun c => (f c).val
  have h : tallies r n ⊆ univ.image read := by
    intro m hm
    have htotal := (mem_tallies m).mp hm
    have hc (c : Letter r) : m c ≤ n :=
      (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans_eq htotal
    exact mem_image.mpr ⟨fun c => ⟨m c, Nat.lt_succ_of_le (hc c)⟩,mem_univ _,rfl⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,show Fintype.card (Letter r) = r+1 from
    Fintype.card_fin _]

theorem split_words (r n : ℕ) :
    Fintype.card (Corner.Word n r) = ∑ m ∈ tallies r n, Nat.multinomial univ m := by
  have maps : ∀ w ∈ (univ : Finset (Corner.Word n r)), tally w ∈ tallies r n :=
    fun _ hw => mem_image_of_mem _ hw
  rw [← card_univ,card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun m hm => ?_
  exact words_card m (by rw [Fintype.card_fin]; exact (mem_tallies m).mp hm)

theorem maximum (r n : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M) ∧
      ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧ (Nat.multinomial univ m : ℝ) = M := by
  have he : (tallies r n).Nonempty :=
    ⟨tally (fun _ : Fin n => (0 : Letter r)), mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨m,hm,hmax⟩ := (tallies r n).exists_max_image
    (fun a => (Nat.multinomial univ a : ℝ)) he
  exact ⟨_,Nat.cast_pos.mpr (Nat.multinomial_pos _ m),
    fun a ha => hmax a ((mem_tallies a).mpr ha),m,(mem_tallies m).mp hm,rfl⟩

theorem word_bound {M : ℝ}
    (hM : ∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M) :
    (Fintype.card (Corner.Word n r) : ℝ) ≤ ((n:ℝ)+1)^(r+1)*M := by
  obtain ⟨L,hL,_,m,hm,he⟩ := maximum r n
  have hp : 0 ≤ M := hL.le.trans (he.symm.le.trans (hM m hm))
  rw [split_words, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ tallies r n, M :=
      sum_le_sum fun a ha => hM a ((mem_tallies a).mp ha)
    _ ≤ ((n:ℝ)+1)^(r+1)*M := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count r n) hp

#print axioms mem_tallies
#print axioms count
#print axioms split_words
#print axioms maximum
#print axioms word_bound
end Dasef.LayerCeiling
