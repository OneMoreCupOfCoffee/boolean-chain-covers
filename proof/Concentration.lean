import Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second moments for a fixed letter, on the actual uniform word layer -/

noncomputable section
open Finset Dasef.Layers

namespace Dasef.Concentration

variable {Ω C B : Type} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
  (m : C → ℕ) (c : C)

def centered (w : Ω → C) (x : Ω) : ℝ :=
  (if w x = c then 1 else 0) - (m c : ℝ) / Fintype.card Ω

theorem swap_mem (x y : Ω) (w : Ω → C) (hw : w ∈ words Ω m) :
    w ∘ Equiv.swap x y ∈ words Ω m := by
  rw [mem_words, ← (mem_words _ _).mp hw]
  funext a
  simp only [tally, Fintype.card_subtype, Finset.card_filter, Function.comp_apply]
  exact Fintype.sum_equiv (Equiv.swap x y) _ _ (fun _ => rfl)

theorem centered_sum (w : Ω → C) (hw : w ∈ words Ω m) :
    ∑ x, centered m c w x = 0 := by
  have h : (∑ x, if w x = c then (1 : ℝ) else 0) = (m c : ℝ) := by
    rw [sum_boole, ← (mem_words _ _).mp hw, tally, Fintype.card_subtype]
  unfold centered
  rw [sum_sub_distrib, h, sum_const, nsmul_eq_mul, card_univ]
  by_cases hn : Fintype.card Ω = 0
  · have hz : m c = 0 := by
      rw [← (mem_words _ _).mp hw, tally]
      exact Nat.eq_zero_of_le_zero (hn ▸ Fintype.card_subtype_le _)
    simp [hz]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), sub_self]

theorem centered_mean (x : Ω) : (∑ w ∈ words Ω m, centered m c w x) = 0 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have eq (y : Ω) (_ : y ∈ univ) :
      (∑ w ∈ words Ω m, centered m c w y) = ∑ w ∈ words Ω m, centered m c w x := by
    refine sum_nbij' (· ∘ Equiv.swap x y) (· ∘ Equiv.swap x y)
      (swap_mem m x y) (swap_mem m x y)
      (by intros; funext; simp) (by intros; funext; simp) ?_
    intro w _
    simp [centered]
  have h : (∑ y, ∑ w ∈ words Ω m, centered m c w y) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero (centered_sum m c)
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, card_univ] at h
  exact (mul_eq_zero.mp h).resolve_left hn

def joint (x y : Ω) := ∑ w ∈ words Ω m, centered m c w x * centered m c w y

theorem off_diagonal (x y : Ω) (hxy : x ≠ y) : joint m c x y ≤ 0 := by
  have eq (z : Ω) (hxz : x ≠ z) : joint m c x z = joint m c x y := by
    unfold joint
    refine sum_nbij' (· ∘ Equiv.swap y z) (· ∘ Equiv.swap y z)
      (swap_mem m y z) (swap_mem m y z)
      (by intros; funext; simp) (by intros; funext; simp) ?_
    intro w _
    simp [centered, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have total : (∑ z, joint m c x z) = 0 := by
    unfold joint
    rw [sum_comm]
    refine sum_eq_zero fun w hw => ?_
    rw [← mul_sum, centered_sum m c w hw, mul_zero]
  by_contra! hp
  have hd : 0 ≤ joint m c x x := sum_nonneg fun _ _ => mul_self_nonneg _
  have he : 0 < ∑ z ∈ univ.erase x, joint m c x z := by
    refine sum_pos (fun z hz => ?_) ⟨y, mem_erase.mpr ⟨Ne.symm hxy, mem_univ _⟩⟩
    rw [eq z (Ne.symm (mem_erase.mp hz).1)]
    exact hp
  rw [← sum_erase_add _ _ (mem_univ x)] at total
  exact (add_pos_of_pos_of_nonneg he hd).ne total.symm

theorem diagonal (x : Ω) : joint m c x x ≤ ((words Ω m).card : ℝ) := by
  have hn : 0 < (Fintype.card Ω : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h (w) (hw : w ∈ words Ω m) : centered m c w x * centered m c w x ≤ 1 := by
    have hm : m c ≤ Fintype.card Ω := by
      rw [← (mem_words _ _).mp hw, tally]
      exact Fintype.card_subtype_le _
    have hp : 0 ≤ (m c : ℝ) / Fintype.card Ω := div_nonneg (Nat.cast_nonneg _) hn.le
    have hq : (m c : ℝ) / Fintype.card Ω ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr hm)
    have habs : |centered m c w x| ≤ 1 := by
      unfold centered
      split <;> apply abs_le.mpr <;> constructor <;> linarith
    simpa [sq] using (sq_le_sq.mpr (by simpa using habs : |centered m c w x| ≤ |(1 : ℝ)|))
  exact (sum_le_sum h).trans (by simp)

/-- No independence assumption on the sampled sites. The mixed terms are nonpositive. -/
theorem second_moment (S : Finset Ω) :
    (∑ w ∈ words Ω m, (∑ x ∈ S, centered m c w x)^2) ≤
      (S.card : ℝ) * (words Ω m).card := by
  have bound (x) (hx : x ∈ S) : (∑ y ∈ S, joint m c x y) ≤ ((words Ω m).card : ℝ) := by
    rw [← sum_erase_add _ _ hx]
    exact le_trans (add_le_of_nonpos_left (sum_nonpos fun y hy =>
      off_diagonal m c x y (Ne.symm (mem_erase.mp hy).1))) (diagonal m c x)
  have he : (∑ w ∈ words Ω m, (∑ x ∈ S, centered m c w x)^2) =
      ∑ x ∈ S, ∑ y ∈ S, joint m c x y := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    unfold joint
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact (sum_le_sum bound).trans (by rw [sum_const, nsmul_eq_mul])

/-! ## Cell events on the count table -/

variable [Fintype B] [DecidableEq B]

def center (size : B → ℕ) (m : C → ℕ) (b : B) (c : C) : ℝ :=
  (size b : ℝ) * ((m c : ℝ) / ↑(∑ b, size b : ℕ))

variable (size : B → ℕ)

def row (b : B) : Finset (Sites size) :=
  univ.map ⟨fun j : Fin (size b) => ⟨b, j⟩,
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

omit [DecidableEq B] [Fintype B] in
theorem row_card (b : B) : (row size b).card = size b := by
  rw [row, card_map, card_univ, Fintype.card_fin]

omit [DecidableEq B] [Fintype C] in
theorem deviation (b : B) (w : Sites size → C) :
    (∑ x ∈ row size b, centered m c w x) = (table size w b c : ℝ) - center size m b c := by
  unfold centered
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, row_card, row, sum_map, center]
  simp only [Sites, Fintype.card_sigma, Fintype.card_fin, table, tally, Fintype.card_subtype,
    natCast_card_filter]
  rfl

theorem cell_mean (hm : ∑ c, m c = ∑ b, size b) (b : B) :
    (∑ T ∈ tables size m, weight m T * ((T b c : ℝ) - center size m b c)) = 0 := by
  rw [← expected_table size m hm (fun T => (T b c : ℝ) - center size m b c)]
  simp only [← deviation]
  rw [sum_comm]
  have h : ∀ x ∈ row size b, (∑ w ∈ words (Sites size) m, centered m c w x) = 0 :=
    fun x _ => centered_mean m c x
  rw [sum_eq_zero h, zero_div]

theorem cell_variance (hm : ∑ c, m c = ∑ b, size b) (b : B) :
    (∑ T ∈ tables size m, weight m T * ((T b c : ℝ) - center size m b c)^2) ≤ (size b : ℝ) := by
  rw [← expected_table size m hm (fun T => ((T b c : ℝ) - center size m b c)^2)]
  have hp : 0 < ((words (Sites size) m).card : ℝ) :=
    Nat.cast_pos.mpr (by rw [layer_card size m hm]; exact Nat.multinomial_pos _ _)
  rw [div_le_iff₀ hp]
  simpa only [deviation, row_card] using second_moment m c (row size b)

omit [DecidableEq C] [DecidableEq B] in
private theorem weight_pos (T : B → C → ℕ) : 0 ≤ weight m T :=
  div_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem second_tail {u d : ℝ} (hu : 0 < u) (F : (B → C → ℕ) → ℝ)
    (hf : ∀ T, 0 ≤ F T) (hs : (∑ T ∈ tables size m, weight m T * F T) ≤ d)
    (P : (B → C → ℕ) → Prop) [DecidablePred P] (he : ∀ T, P T → u^2 ≤ F T) :
    (∑ T ∈ (tables size m).filter P, weight m T) ≤ d / u^2 := by
  rw [le_div_iff₀ (pow_pos hu _), sum_mul]
  refine le_trans ?_ hs
  refine (sum_le_sum (g := fun T => weight m T * F T) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ =>
      mul_nonneg (weight_pos m T) (hf T)))
  exact fun T hT => mul_le_mul_of_nonneg_left (he T (mem_filter.mp hT).2) (weight_pos m T)

theorem cell_tail (hm : ∑ c, m c = ∑ b, size b) (b : B) {u : ℝ} (hu : 0 < u) :
    (∑ T ∈ (tables size m).filter (fun T => u ≤ |(T b c : ℝ) - center size m b c|),
       weight m T) ≤ (size b : ℝ) / u^2 := by
  refine second_tail m size hu _ (fun _ => sq_nonneg _) (cell_variance m c size hm b) _ ?_
  exact fun _ h => sq_le_sq.mpr (by rw [abs_of_pos hu]; exact h)

/-- The sum of the cell variances is at most alphabet size times population.
This controls the exceptional set simultaneously over all rows and letters. -/
theorem table_tail (hm : ∑ c, m c = ∑ b, size b) {u : ℝ} (hu : 0 < u) :
    (∑ T ∈ (tables size m).filter
      (fun T => ∃ b c, u ≤ |(T b c : ℝ) - center size m b c|), weight m T)
      ≤ (Fintype.card C : ℝ) * ↑(∑ b, size b : ℕ) / u^2 := by
  let F := fun (T : B → C → ℕ) b c => ((T b c : ℝ) - center size m b c)^2
  have hf (T b c) : 0 ≤ F T b c := sq_nonneg _
  have hb : (∑ T ∈ tables size m, weight m T * ∑ b, ∑ c, F T b c)
      ≤ (Fintype.card C : ℝ) * ↑(∑ b, size b : ℕ) := by
    calc
      _ = ∑ b, ∑ c, ∑ T ∈ tables size m, weight m T * F T b c := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ b, ∑ _ : C, (size b : ℝ) :=
        sum_le_sum fun b _ => sum_le_sum fun c _ => cell_variance m c size hm b
      _ = _ := by rw [Nat.cast_sum, mul_sum]; simp only [sum_const, nsmul_eq_mul, card_univ]
  refine second_tail m size hu _ (fun T => sum_nonneg fun b _ =>
    sum_nonneg fun c _ => hf T b c) hb _ ?_
  rintro T ⟨b, c, h⟩
  refine le_trans ?_ (single_le_sum (fun b _ => sum_nonneg fun c _ => hf T b c) (mem_univ b))
  refine le_trans ?_ (single_le_sum (fun c _ => hf T b c) (mem_univ c))
  exact sq_le_sq.mpr (by rw [abs_of_pos hu]; exact h)

#print axioms row_card
#print axioms deviation
#print axioms cell_mean
#print axioms cell_variance
#print axioms cell_tail
#print axioms table_tail
#print axioms swap_mem
#print axioms centered_sum
#print axioms centered_mean
#print axioms off_diagonal
#print axioms diagonal
#print axioms second_moment

end Dasef.Concentration
