import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! # Uniform word layers and margin-constrained count tables -/

noncomputable section
open Finset

namespace Dasef.Layers

variable {C Ω B : Type}

/-! ## Label the individual occurrences of each letter -/

private abbrev Orders (m : C → ℕ) (w : Ω → C) :=
  (c : C) → Fin (m c) ≃ {x // w x = c}

private def assemble (m : C → ℕ) (D : Σ w : Ω → C, Orders m w) :
    (Σ c, Fin (m c)) ≃ Ω :=
  (Equiv.sigmaCongrRight D.2).trans (Equiv.sigmaFiberEquiv D.1)

/-- Numbering every occurrence of each letter produces a bijection from
the labeled slots to sites. Erasing those numbers recovers the word. -/
private theorem assemble_bijective (m : C → ℕ) :
    Function.Bijective (assemble (Ω := Ω) m) := by
  constructor
  · rintro ⟨w, D⟩ ⟨w', D'⟩ h
    have hw : w = w' := by
      funext x
      exact congrArg (fun e : (Σ c, Fin (m c)) ≃ Ω => (e.symm x).1) h
    subst w'
    have he : D = D' := by
      funext c
      apply Equiv.ext
      intro j
      exact Subtype.ext (Equiv.congr_fun h ⟨c, j⟩)
    rw [he]
  · intro e
    let w := fun x => (e.symm x).1
    let f (c : C) (j : Fin (m c)) : {x // w x = c} := ⟨e ⟨c, j⟩, by simp [w]⟩
    have h (c : C) : Function.Bijective (f c) := by
      constructor
      · intro i j hi
        have hs : (⟨c,i⟩ : Σ c, Fin (m c)) = ⟨c,j⟩ :=
          e.injective (congrArg Subtype.val hi)
        exact Sigma.mk.inj_iff.mp hs |>.2 |> eq_of_heq
      · rintro ⟨x, hx⟩
        obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective x
        have hd : d = c := by simpa [w] using hx
        subst d
        exact ⟨j, rfl⟩
    refine ⟨⟨w, fun c => Equiv.ofBijective (f c) (h c)⟩, ?_⟩
    apply Equiv.ext
    rintro ⟨c, j⟩
    rfl

variable [Fintype C] [DecidableEq C]

def tally [Fintype Ω] (w : Ω → C) (c : C) : ℕ := Fintype.card {x // w x = c}

def words (Ω : Type) [Fintype Ω] [DecidableEq Ω] (m : C → ℕ) : Finset (Ω → C) :=
  univ.filter fun w => tally w = m

section Words

variable [Fintype Ω] [DecidableEq Ω]

@[simp] theorem mem_words (m : C → ℕ) (w : Ω → C) :
    w ∈ words Ω m ↔ tally w = m := by simp [words]

omit [DecidableEq Ω] in
theorem tally_total (w : Ω → C) : (∑ c, tally w c) = Fintype.card Ω := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv w), Fintype.card_sigma]
  rfl

private theorem orders_card (m : C → ℕ) (w : Ω → C) :
    Fintype.card (Orders m w) = if tally w = m then ∏ c, (m c).factorial else 0 := by
  by_cases h : tally w = m
  · rw [ite_eq_left h, Fintype.card_pi]
    refine prod_congr rfl fun c _ => ?_
    have hc : Fintype.card (Fin (m c)) = Fintype.card {x // w x = c} := by
      rw [Fintype.card_fin]
      exact (congrFun h c).symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin]
  · rw [ite_eq_right h, Fintype.card_eq_zero_iff]
    refine ⟨fun D => h ?_⟩
    funext c
    exact (Fintype.card_congr (D c).symm).trans (Fintype.card_fin _)

/-- The number of words with a valid multiplicity vector is its multinomial. -/
theorem words_card (m : C → ℕ) (hm : ∑ c, m c = Fintype.card Ω) :
    (words Ω m).card = Nat.multinomial univ m := by
  let e := Equiv.ofBijective _ (assemble_bijective (Ω := Ω) m)
  have he : Fintype.card (Σ c, Fin (m c)) = Fintype.card Ω := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hm
  have h := Fintype.card_congr e
  change Fintype.card (Σ w : Ω → C, Orders m w) = Fintype.card ((Σ c, Fin (m c)) ≃ Ω) at h
  rw [Fintype.card_sigma, Fintype.card_equiv (Fintype.equivOfCardEq he),
    Fintype.card_sigma] at h
  simp only [orders_card, Fintype.card_fin] at h
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos univ m)
  exact h.trans (Nat.multinomial_spec univ m).symm

end Words

/-! ## Disjoint blocks, including blocks of size zero or one -/

variable [Fintype B] [DecidableEq B] (size : B → ℕ)

abbrev Sites := Σ b, Fin (size b)

def table (w : Sites size → C) (b : B) : C → ℕ := tally (fun j : Fin (size b) => w ⟨b,j⟩)

def tables (m : C → ℕ) := (words (Sites size) m).image (table size)

def Feasible (m : C → ℕ) (T : B → C → ℕ) : Prop :=
  (∀ b, ∑ c, T b c = size b) ∧ (∀ c, ∑ b, T b c = m c)

omit [Fintype C] [DecidableEq B] in
theorem column (w : Sites size → C) (c : C) :
    ∑ b, table size w b c = tally w c := by
  simp only [table, tally, Fintype.card_subtype, Finset.card_filter, Sites, Fintype.sum_sigma]

omit [Fintype B] [DecidableEq B] [Fintype C] in
private def rowEquiv (T : B → C → ℕ) :
    {w // table size w = T} ≃ (∀ b, {u : Fin (size b) → C // tally u = T b}) where
  toFun w b := ⟨fun j => w.1 ⟨b, j⟩, congrFun w.2 b⟩
  invFun u := ⟨fun x => (u x.1).1 x.2, funext fun b => (u b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each feasible row can be filled independently once its counts are fixed. -/
theorem table_card (T : B → C → ℕ) (h : ∀ b, ∑ c, T b c = size b) :
    (univ.filter fun w => table size w = T).card = ∏ b, Nat.multinomial univ (T b) := by
  rw [← Fintype.card_subtype (fun w => table size w = T),
    Fintype.card_congr (rowEquiv size T), Fintype.card_pi]
  refine prod_congr rfl fun b _ => ?_
  rw [Fintype.card_subtype]
  exact words_card _ (by rw [Fintype.card_fin, h b])

/-- Every nonnegative table with the required row and column sums occurs. -/
theorem mem_tables (m : C → ℕ) (T : B → C → ℕ) :
    T ∈ tables size m ↔ Feasible size m T := by
  rw [tables, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    constructor
    · intro b
      rw [table, tally_total, Fintype.card_fin]
    · intro c
      rw [column, (mem_words _ _).mp hw]
  · intro h
    have hp : 0 < (univ.filter fun w => table size w = T).card := by
      rw [table_card size T h.1]
      exact prod_pos fun _ _ => Nat.multinomial_pos _ _
    obtain ⟨w, hw⟩ := card_pos.mp hp
    have ht := (mem_filter.mp hw).2
    refine ⟨w, (mem_words _ _).mpr ?_, ht⟩
    funext c
    rw [← column size, ht, h.2 c]

/-! ## The joint probability law on count tables -/

theorem layer_card (m : C → ℕ) (hm : ∑ c, m c = ∑ b, size b) :
    (words (Sites size) m).card = Nat.multinomial univ m := by
  apply words_card
  simpa only [Sites, Fintype.card_sigma, Fintype.card_fin] using hm

theorem fiber_card (m : C → ℕ) (T : B → C → ℕ) (hT : Feasible size m T) :
    ((words (Sites size) m).filter fun w => table size w = T).card =
      ∏ b, Nat.multinomial univ (T b) := by
  have he : ((words (Sites size) m).filter fun w => table size w = T) =
      univ.filter fun w => table size w = T := by
    ext w
    simp only [mem_filter, mem_words, mem_univ, true_and, and_iff_right_iff_imp]
    intro hw
    funext c
    rw [← column size, hw, hT.2]
  rw [he, table_card size T hT.1]

def probability (m : C → ℕ) (T : B → C → ℕ) : ℝ :=
  (((words (Sites size) m).filter fun w => table size w = T).card : ℝ) /
    (words (Sites size) m).card

def weight (m : C → ℕ) (T : B → C → ℕ) : ℝ :=
  (∏ b, (Nat.multinomial univ (T b) : ℝ)) / Nat.multinomial univ m

/-- Exact mass at a feasible table, by counting the event and the sample space. -/
theorem table_probability (m : C → ℕ) (T : B → C → ℕ)
    (hm : ∑ c, m c = ∑ b, size b) (hT : Feasible size m T) :
    probability size m T = weight m T := by
  rw [probability, fiber_card size m T hT, layer_card size m hm, Nat.cast_prod]
  rfl

theorem impossible (m : C → ℕ) (T : B → C → ℕ) (hT : ¬ Feasible size m T) :
    probability size m T = 0 := by
  have hs : ((words (Sites size) m).filter fun w => table size w = T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hT ((mem_tables size m T).mp (mem_image.mpr ⟨w, mem_filter.mp hw⟩))
  rw [probability, hs, card_empty, Nat.cast_zero, zero_div]

theorem sum_counts (m : C → ℕ) (hm : ∑ c, m c = ∑ b, size b) :
    (∑ T ∈ tables size m, ∏ b, Nat.multinomial univ (T b)) = Nat.multinomial univ m := by
  rw [← layer_card size m hm, card_eq_sum_card_image (table size)]
  exact sum_congr rfl fun T hT => (fiber_card size m T ((mem_tables _ _ _).mp hT)).symm

theorem normalized (m : C → ℕ) (hm : ∑ c, m c = ∑ b, size b) :
    (∑ T ∈ tables size m, weight m T) = 1 := by
  have h : (Nat.multinomial univ m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  unfold weight
  simp only [← sum_div, ← Nat.cast_prod, ← Nat.cast_sum, sum_counts size m hm, div_self h]

/-- A function of a uniform word's table has the corresponding weighted average. -/
theorem expected_table (m : C → ℕ) (hm : ∑ c, m c = ∑ b, size b)
    (F : (B → C → ℕ) → ℝ) :
    (∑ w ∈ words (Sites size) m, F (table size w)) / (words (Sites size) m).card =
      ∑ T ∈ tables size m, weight m T * F T := by
  have maps : ∀ w ∈ words (Sites size) m, table size w ∈ tables size m :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to' maps F, sum_div, layer_card size m hm]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_const, nsmul_eq_mul, fiber_card size m T ((mem_tables _ _ _).mp hT), Nat.cast_prod,
    weight, div_mul_eq_mul_div]

#print axioms layer_card
#print axioms fiber_card
#print axioms table_probability
#print axioms impossible
#print axioms sum_counts
#print axioms normalized
#print axioms expected_table
#print axioms mem_words
#print axioms tally_total
#print axioms words_card
#print axioms column
#print axioms table_card
#print axioms mem_tables

end Dasef.Layers
