import Endpoint
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Appendix B §2, the law of a marker hash at fixed symbol counts -/

noncomputable section
open Finset Dasef.Designation Dasef.Designation.Block

namespace Dasef.MarkerHash

variable {n k : ℕ}

private theorem unused {X : Finset (Fin n)} (hX : X ∈ rank n k) :
    (univ \ X).card = n - k := by
  rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin, mem_rank.mp hX]

private theorem distinguished (n k : ℕ) (P : Finset (Fin n) → ℝ) :
    (∑ X ∈ rank n k, ∑ x ∈ univ \ X, P (insert x X)) =
      ↑(k + 1 : ℕ) * ∑ Y ∈ rank n (k + 1), P Y := by
  calc
    _ = ∑ Y ∈ rank n (k + 1), ∑ _ ∈ Y, P Y := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun q => ⟨insert q.2 q.1, q.2⟩) (fun q => ⟨q.1.erase q.2, q.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨X, x⟩ h
        obtain ⟨hX, hx⟩ := mem_sigma.mp h
        exact mem_sigma.mpr ⟨mem_rank.mpr (by
          rw [card_insert_of_notMem (mem_sdiff.mp hx).2, mem_rank.mp hX]), mem_insert_self _ _⟩
      · rintro ⟨Y, y⟩ h
        obtain ⟨hY, hy⟩ := mem_sigma.mp h
        exact mem_sigma.mpr ⟨mem_rank.mpr (by
          rw [card_erase_of_mem hy, mem_rank.mp hY, Nat.add_sub_cancel]), by simp⟩
      · rintro ⟨X, x⟩ h
        exact congrArg (fun W => (⟨W, x⟩ : Σ _ : Finset (Fin n), Fin n))
          (erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2)
      · rintro ⟨Y, y⟩ h
        exact congrArg (fun W => (⟨W, y⟩ : Σ _ : Finset (Fin n), Fin n))
          (insert_erase (mem_sigma.mp h).2)
      · intros; rfl
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun Y hY => ?_
      rw [sum_const, nsmul_eq_mul, mem_rank.mp hY]

/-- Draw k sites uniformly, then add one uniformly chosen unused site.
This gives the uniform (k+1)-set for every observable. -/
theorem last_site (k : ℕ) (P : Finset (Fin n) → ℝ) :
    draw (rank n k) (fun X => draw (univ \ X) (fun x => P (insert x X))) =
      draw (rank n (k + 1)) P := by
  have hc : (↑(k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have sub : (∑ X ∈ rank n k, draw (univ \ X) (fun x => P (insert x X))) =
      (∑ X ∈ rank n k, ∑ x ∈ univ \ X, P (insert x X)) / (↑(n - k : ℕ) : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun X hX => ?_
    rw [draw, unused hX]
  have hn : (↑(n - k : ℕ) : ℝ) * n.choose k =
      (↑(k + 1 : ℕ) : ℝ) * n.choose (k + 1) := by
    rw [mul_comm, mul_comm _ (n.choose (k + 1) : ℝ)]
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm
  rw [draw, sub, distinguished, card_rank, div_div, hn, mul_div_mul_left _ _ hc,
    draw, card_rank]

theorem draw_mono {α : Type} {s : Finset α} {F G : α → ℝ} (h : ∀ X ∈ s, F X ≤ G X) :
    draw s F ≤ draw s G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem draw_add {α : Type} (s : Finset α) (F G : α → ℝ) :
    draw s (fun X => F X + G X) = draw s F + draw s G := by
  simp only [draw, sum_add_distrib, add_div]

open scoped Classical in
def bad (ok : Finset (Fin n) → Prop) (X : Finset (Fin n)) : ℝ := if ok X then 0 else 1

def exceptional (k : ℕ) (ok : Finset (Fin n) → Prop) := draw (rank n k) (bad ok)

section Hash

variable {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]

def positions (ρ : Fin n → A) (a : A) := univ.filter (fun x => ρ x = a)

def remaining (ρ : Fin n → A) (X : Finset (Fin n)) (a : A) :=
  (positions ρ a \ X).card

def atom (ρ : Fin n → A) (a : A) (X : Finset (Fin n)) : ℝ :=
  if ∑ x ∈ X, ρ x = a then 1 else 0

def probability (ρ : Fin n → A) (j : ℕ) (a : A) := draw (rank n j) (atom ρ a)

omit [Fintype A] in
theorem last_residue (ρ : Fin n → A) (a : A) {X : Finset (Fin n)} (hX : X ∈ rank n k) :
    draw (univ \ X) (fun x => atom ρ a (insert x X)) =
      (remaining ρ X (a - ∑ y ∈ X, ρ y) : ℝ) / ↑(n - k : ℕ) := by
  let b := a - ∑ y ∈ X, ρ y
  have hf : (univ \ X).filter (fun x => ρ x = b) = positions ρ b \ X := by
    ext
    simp [positions, and_comm]
  rw [draw, unused hX]
  have he : (∑ x ∈ univ \ X, atom ρ a (insert x X)) =
      ∑ x ∈ univ \ X, if ρ x = b then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun x hx => ?_
    simp only [atom, sum_insert (mem_sdiff.mp hx).2, ← eq_sub_iff_add_eq, b]
  rw [he, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- A simultaneous bound on remaining multiplicities controls every target hash.
No independence between different residues is assumed. -/
theorem atom_bounds (ρ : Fin n → A) (a : A) (hk : k < n) (δ : ℝ) (hδ : 0 ≤ δ)
    (ok : Finset (Fin n) → Prop)
    (h : ∀ X ∈ rank n k, ok X → ∀ b,
      (1 - δ) / (Fintype.card A : ℝ) ≤ (remaining ρ X b : ℝ) / ↑(n - k : ℕ) ∧
      (remaining ρ X b : ℝ) / ↑(n - k : ℕ) ≤ (1 + δ) / (Fintype.card A : ℝ)) :
    (1 - δ) / (Fintype.card A : ℝ) - exceptional k ok ≤ probability ρ (k + 1) a ∧
      probability ρ (k + 1) a ≤ (1 + δ) / (Fintype.card A : ℝ) + exceptional k ok := by
  classical
  let F := fun X => draw (univ \ X) (fun x => atom ρ a (insert x X))
  let lo := (1 - δ) / (Fintype.card A : ℝ)
  let hi := (1 + δ) / (Fintype.card A : ℝ)
  have hlo : lo ≤ 1 := by
    unfold lo
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := A))), one_mul]
    exact (sub_le_self _ hδ).trans (Nat.one_le_cast.mpr Fintype.card_pos)
  have hhi : 0 ≤ hi := div_nonneg (add_nonneg zero_le_one hδ) (Nat.cast_nonneg _)
  have pair (X) (hX : X ∈ rank n k) : lo ≤ F X + bad ok X ∧ F X ≤ hi + bad ok X := by
    by_cases hyes : ok X
    · simp only [bad, hyes, ↓reduceIte, add_zero, F, last_residue ρ a hX]
      exact h X hX hyes _
    · have hp : (univ \ X).Nonempty := card_pos.mp (by rw [unused hX]; omega)
      have hlow : 0 ≤ F X := draw_nonneg _ _ (by intro x; unfold atom; split <;> simp)
      have hhigh : F X ≤ 1 := by
        refine le_trans (draw_mono ?_) (draw_const hp 1).le
        intro x _
        unfold atom
        split <;> simp
      simp only [bad, hyes, ↓reduceIte]
      exact ⟨hlo.trans (le_add_of_nonneg_left hlow), hhigh.trans (le_add_of_nonneg_left hhi)⟩
  have hp : (rank n k).Nonempty := card_pos.mp (by rw [card_rank]; exact Nat.choose_pos hk.le)
  unfold probability exceptional
  rw [← last_site k, sub_le_iff_le_add]
  constructor
  · refine (draw_const hp lo).ge.trans ?_
    rw [← draw_add]
    exact draw_mono fun X hX => (pair X hX).1
  · refine le_trans ?_ (add_le_add_left (draw_const hp hi).le _)
    rw [← draw_add]
    exact draw_mono fun X hX => (pair X hX).2

end Hash

/-! ## A finite tail estimate, by counting distinguished t-subsets -/

def tail (n k s h t : ℕ) : ℝ :=
  ((s.choose t : ℝ) * (n - t).choose (k - t)) / ((h.choose t : ℝ) * n.choose k)

def exceeds (S : Finset (Fin n)) (h : ℕ) (X : Finset (Fin n)) : ℝ :=
  if h ≤ (S ∩ X).card then 1 else 0

theorem subset_moment (S : Finset (Fin n)) {t : ℕ} (ht : t ≤ k) :
    (∑ X ∈ rank n k, ((S ∩ X).card.choose t : ℝ)) =
      (S.card.choose t : ℝ) * (n - t).choose (k - t) := by
  let P := fun X T : Finset (Fin n) => if T ⊆ X then (1 : ℝ) else 0
  have row (X : Finset (Fin n)) :
      (∑ T ∈ S.powersetCard t, P X T) = ((S ∩ X).card.choose t : ℝ) := by
    have hf : (S.powersetCard t).filter (· ⊆ X) = (S ∩ X).powersetCard t := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      exact and_right_comm
    unfold P
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  have col (T) (hT : T ∈ S.powersetCard t) :
      (∑ X ∈ rank n k, P X T) = ((n - t).choose (k - t) : ℝ) := by
    have hc := (mem_powersetCard.mp hT).2
    unfold P rank
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      card_filter_powersetCard_subset _ _ _ (subset_univ T) (hc.trans_le ht),
      card_univ, Fintype.card_fin, hc]
  simp_rw [← row]
  rw [sum_comm, sum_congr rfl col, sum_const, nsmul_eq_mul, card_powersetCard]

theorem hypergeometric_tail (S : Finset (Fin n)) {t h : ℕ}
    (hk : k ≤ n) (ht : t ≤ k) (hh : t ≤ h) :
    draw (rank n k) (exceeds S h) ≤ tail n k S.card h t := by
  have hp : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hq : 0 < (h.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh)
  have b (X : Finset (Fin n)) : (h.choose t : ℝ) * exceeds S h X ≤ ((S ∩ X).card.choose t : ℝ) := by
    unfold exceeds
    split
    next hx =>
      rw [mul_one]
      exact Nat.cast_le.mpr (Nat.choose_le_choose _ hx)
    next =>
      rw [mul_zero]
      exact Nat.cast_nonneg _
  rw [draw, card_rank, tail, ← div_div, div_le_div_iff_of_pos_right hp, le_div_iff₀' hq,
    mul_sum, ← subset_moment S ht]
  exact sum_le_sum fun X _ => b X

theorem complement (hk : k ≤ n) (F : Finset (Fin n) → ℝ) :
    draw (rank n k) (fun X => F (univ \ X)) = draw (rank n (n - k)) F := by
  rw [draw, draw, card_rank, card_rank, Nat.choose_symm hk]
  congr 1
  refine sum_nbij' (fun X => univ \ X) (fun Y => univ \ Y)
    (fun X hX => mem_rank.mpr (unused hX))
    (fun Y hY => mem_rank.mpr ((unused hY).trans (by omega)))
    (fun X _ => Finset.sdiff_sdiff_eq_self (subset_univ X))
    (fun Y _ => Finset.sdiff_sdiff_eq_self (subset_univ Y)) (fun _ _ => rfl)

private theorem ratio_power (a b t : ℕ) (hb : t ≤ b) :
    (a.choose t : ℝ) / b.choose t ≤ ((a : ℝ) / ↑(b + 1 - t : ℕ)) ^ t := by
  have hn : 0 < (↑(b + 1 - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hb)) (pow_pos hn _)]
  have bound : a.choose t * (b + 1 - t)^t ≤ a^t * b.choose t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
    rw [← Nat.mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.mul_left_comm (Nat.factorial t) (a ^ t), ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.pow_sub_le_descFactorial _ _)
  exact_mod_cast bound

/-- The t-subset estimate decays geometrically whenever the displayed base is
strictly less than one. The order may depend on the population size. -/
theorem tail_power {s h t : ℕ} (hk : k ≤ n) (ht : t ≤ k) (hh : t ≤ h) :
    tail n k s h t ≤
      ((s : ℝ) / ↑(h + 1 - t : ℕ) * ((k : ℝ) / ↑(n + 1 - t : ℕ))) ^ t := by
  have hp : (h.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hh).ne'
  have hn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hm : (n.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (ht.trans hk)).ne'
  have eq : ((n - t).choose (k - t) : ℝ) * n.choose t = (k.choose t : ℝ) * n.choose k := by
    rw [mul_comm, mul_comm _ (n.choose k : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := n) ht).symm
  calc
    _ = (s.choose t : ℝ) / h.choose t * ((k.choose t : ℝ) / n.choose t) := by
      rw [tail, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp hn) (mul_ne_zero hp hm)]
      calc
        _ = ((s.choose t : ℝ) * h.choose t) * (((n - t).choose (k - t) : ℝ) * n.choose t) := by
          ac_rfl
        _ = _ := by rw [eq]; ac_rfl
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (ratio_power _ _ _ hh) (ratio_power _ _ _ (ht.trans hk))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

section Typical

variable {A : Type} [DecidableEq A] [Fintype A] (ρ : Fin n → A) (upper used : A → ℕ)

/-- Both thresholds are exclusive. The second limits sites already selected. -/
def typical (X : Finset (Fin n)) : Prop := ∀ b,
  (positions ρ b ∩ (univ \ X)).card < upper b ∧ (positions ρ b ∩ X).card < used b

theorem atypical_bound (hk : k < n) {t : ℕ} (ht : t ≤ k) (ht' : t ≤ n - k)
    (hc : ∀ b, t ≤ upper b ∧ t ≤ used b) :
    exceptional k (typical ρ upper used) ≤
      ∑ b, (tail n (n - k) (positions ρ b).card (upper b) t +
        tail n k (positions ρ b).card (used b) t) := by
  classical
  let F := fun X b => exceeds (positions ρ b) (upper b) (univ \ X) +
    exceeds (positions ρ b) (used b) X
  have union (X) : bad (typical ρ upper used) X ≤ ∑ b, F X b := by
    have hF : ∀ b, 0 ≤ F X b := by
      intro b
      apply add_nonneg <;> unfold exceeds <;> split <;> simp
    by_cases yes : typical ρ upper used X
    · simp only [bad, yes, ↓reduceIte]
      exact sum_nonneg fun b _ => hF b
    · simp only [bad, yes, ↓reduceIte]
      obtain ⟨b, hb⟩ := not_forall.mp yes
      refine le_trans ?_ (single_le_sum (fun b _ => hF b) (mem_univ b))
      unfold F exceeds
      split <;> split <;> first | solve | simp | omega
  refine le_trans (draw_mono (s := rank n k) (fun X _ => union X)) ?_
  rw [draw, sum_comm, sum_div]
  refine sum_le_sum fun b _ => ?_
  change draw (rank n k) (fun X => F X b) ≤ _
  unfold F
  rw [draw_add, complement hk.le (exceeds (positions ρ b) (upper b))]
  exact add_le_add (hypergeometric_tail _ (Nat.sub_le _ _) ht' (hc b).1)
    (hypergeometric_tail _ hk.le ht (hc b).2)

variable [AddCommGroup A]

/-- End-to-end finite estimate for the residue sum of a uniform (k+1)-set.
The user may choose integer thresholds separately for each residue. -/
theorem hash_bounds (a : A) (hk : k < n) (δ : ℝ) (hδ : 0 ≤ δ)
    {t : ℕ} (ht : t ≤ k) (ht' : t ≤ n - k)
    (hc : ∀ b, t ≤ upper b ∧ t ≤ used b)
    (hl : ∀ b, (1 - δ) / (Fintype.card A : ℝ) ≤
      (↑((positions ρ b).card + 1 - used b : ℕ) : ℝ) / ↑(n - k : ℕ))
    (hu : ∀ b, (↑(upper b - 1 : ℕ) : ℝ) / ↑(n - k : ℕ) ≤
      (1 + δ) / (Fintype.card A : ℝ)) :
    let ε := ∑ b, (tail n (n - k) (positions ρ b).card (upper b) t +
      tail n k (positions ρ b).card (used b) t)
    (1 - δ) / (Fintype.card A : ℝ) - ε ≤ probability ρ (k + 1) a ∧
      probability ρ (k + 1) a ≤ (1 + δ) / (Fintype.card A : ℝ) + ε := by
  have hb := atypical_bound ρ upper used hk ht ht' hc
  have htyp (X : Finset (Fin n)) (_ : X ∈ rank n k) (ok : typical ρ upper used X) (b : A) :
      (1 - δ) / (Fintype.card A : ℝ) ≤ (remaining ρ X b : ℝ) / ↑(n - k : ℕ) ∧
      (remaining ρ X b : ℝ) / ↑(n - k : ℕ) ≤ (1 + δ) / (Fintype.card A : ℝ) := by
    have hs := card_sdiff_add_card_inter (positions ρ b) X
    obtain ⟨ha, hc'⟩ := ok b
    rw [← Finset.inter_sdiff_assoc, inter_univ] at ha
    unfold remaining
    constructor
    · exact (hl b).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)).trans (hu b)
  obtain ⟨low, high⟩ := atom_bounds ρ a hk δ hδ _ htyp
  exact ⟨(sub_le_sub_left hb _).trans low, high.trans (add_le_add_right hb _)⟩

end Typical

#print axioms hash_bounds
#print axioms tail_power
#print axioms draw_add
#print axioms draw_mono
#print axioms subset_moment
#print axioms hypergeometric_tail
#print axioms complement
#print axioms atypical_bound
#print axioms last_site
#print axioms last_residue
#print axioms atom_bounds

end Dasef.MarkerHash
