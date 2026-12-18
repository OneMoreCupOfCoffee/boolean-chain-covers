import FibreRows
import RegionTail

/-! Each tail is measured in the uniform layer before any hashing.
Relabel the entire set of sites by one initial interval, then transport
the event for a named marker region back to the count table law. -/
noncomputable section
namespace Dasef.Fibre
open Finset Layers Words Conditional MarkerHash MarkerRate Real
variable {r : ℕ} (s : Option (Fin r) → ℕ)

def rowSize (T : Counts r) (j : Fin r) (E : Finset (Letter r)) :=
  ∑ c ∈ E, T (some j) c

def large (j : Fin r) (E : Finset (Letter r)) (h : ℕ) (T : Counts r) : ℝ :=
  if h ≤ rowSize T j E then 1 else 0

def serial : Sites s ≃ Fin (∑ b, s b) :=
  Fintype.equivOfCardEq (by simp only [Sites, Fintype.card_sigma, Fintype.card_fin])

def place (j : Fin r) : Fin (s (some j)) ↪ Fin (∑ b, s b) where
  toFun i := serial s ⟨some j,i⟩
  inj' := by
    intro i k h
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((serial s).injective h)).2

def region (j : Fin r) := univ.map (place s j)

theorem region_card (j : Fin r) : (region s j).card = s (some j) := by
  rw [region, card_map, card_univ, Fintype.card_fin]

theorem intersect_card (w : Fin (∑ b, s b) → Letter r) (j : Fin r) (E : Finset (Letter r)) :
    (region s j ∩ sites E w).card = rowSize (table s (w ∘ serial s)) j E := by
  have he : region s j ∩ sites E w =
      (sites E (fun i => w (serial s ⟨some j, i⟩))).map (place s j) := by
    ext x
    simp only [region, mem_inter, mem_map, sites, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
  rw [he, card_map, sites_card]
  rfl

theorem series_count (w : Fin (∑ b, s b) → Letter r) :
    tally (w ∘ serial s) = tally w := by
  funext c
  exact Fintype.card_congr (Equiv.subtypeEquiv (serial s) (by intro; rfl))

def series (m : Letter r → ℕ) :
    Row (∑ b, s b) m ≃ {w : Word s // tally w = m} where
  toFun w := ⟨w.1 ∘ serial s, (series_count s w.1).trans w.2⟩
  invFun v := ⟨v.1 ∘ (serial s).symm, by
    rw [← series_count s, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact v.2⟩
  left_inv w := Subtype.ext (by funext x; simp)
  right_inv v := Subtype.ext (by funext x; simp)

def Fits (m : Letter r → ℕ) (j : Fin r) (E : Finset (Letter r)) (h : ℕ) (γ : ℝ) : Prop :=
  let n := ∑ b, s b
  let N := s (some j)
  let a := ∑ c ∈ E, m c
  0 < n ∧ a ≤ n ∧ 0 < γ ∧ γ ≤ 1 ∧ 8 ≤ γ * N ∧ order N γ ≤ a ∧
    2 * order N γ ≤ n ∧ (N : ℝ) * a / n + γ * N ≤ (h : ℝ) + 1

theorem large_tail (m : Letter r → ℕ) (hm : ∑ c, m c = ∑ b, s b)
    (j : Fin r) (E : Finset (Letter r)) (h : ℕ) {γ : ℝ}
    (hf : Fits s m j E h γ) :
    ∑ T ∈ tables s m, weight m T * large j E h T ≤
      exp (-(γ ^ 2 * s (some j) / 56)) := by
  obtain ⟨hn,ha,hγ,hγ1,hb,ht,ht2,hg⟩ := hf
  have aux := region_tail m E (region s j) (h := h) hn ha rfl hγ hγ1
    (by rw [region_card]; exact hb) (by rw [region_card]; exact ht)
    (by rw [region_card]; exact ht2) (by rw [region_card]; exact hg)
  rw [region_card, Fintype.card_congr (series s m), Fintype.card_subtype] at aux
  have hp : (0 : ℝ) < (words (Sites s) m).card := by
    rw [layer_card s m hm]
    exact_mod_cast Nat.multinomial_pos _ _
  rw [← expected_table s m hm, div_le_iff₀ hp, mul_comm]
  refine le_trans ?_ aux
  rw [sum_subtype (words (Sites s) m) (p := fun w => tally w = m) (by intro; exact mem_words _ _),
    ← Equiv.sum_comp (series s m)]
  refine sum_le_sum fun w _ => ?_
  rw [exceeds, intersect_card]
  exact le_rfl

#print axioms region_card
#print axioms intersect_card
#print axioms series_count
#print axioms large_tail
end Dasef.Fibre
