import Layers
import MarkerHash
import Mathlib.Tactic.FieldSimp

/-! Given the table of regional letter counts, rows can be filled independently.
In each row, the union of the positions occupied by any chosen set of letters
is a uniform subset of the corresponding size. No independence across the
unconditional rank layer is needed. -/
noncomputable section
namespace Dasef.Conditional
open Finset Layers Designation Designation.Block
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

def sites (cut : Finset C) (w : Fin n → C) := univ.filter fun i => w i ∈ cut

omit [Fintype C] in
theorem sites_card (cut : Finset C) (w : Fin n → C) :
    (sites cut w).card = ∑ c ∈ cut, tally w c := by
  unfold sites
  rw [← sum_card_fiberwise_eq_card_filter (s := univ) (t := cut) (g := w)]
  simp only [tally, Fintype.card_subtype]

abbrev Row (n : ℕ) (m : C → ℕ) := {w : Fin n → C // tally w = m}

omit [Fintype C] in
private theorem perm_count (w : Fin n → C) (σ : Equiv.Perm (Fin n)) :
    tally (w ∘ σ.symm) = tally w := by
  funext c
  apply Fintype.card_congr
  exact ⟨fun i => ⟨σ.symm i, i.2⟩,
    fun j => ⟨σ j, by simp [j.2]⟩, fun i => Subtype.ext (σ.apply_symm_apply i),
    fun i => Subtype.ext (σ.symm_apply_apply i)⟩

private def relabel (m : C → ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Row n m) where
  toFun w := ⟨w.1 ∘ σ.symm, (perm_count w.1 σ).trans w.2⟩
  invFun w := ⟨w.1 ∘ σ, (perm_count w.1 σ.symm).trans w.2⟩
  left_inv w := by ext; simp
  right_inv w := by ext; simp

omit [Fintype C] in
private theorem sites_relabel (m : C → ℕ) (σ : Equiv.Perm (Fin n)) (cut : Finset C)
    (w : Row n m) : sites cut (relabel m σ w).1 = (sites cut w.1).map σ.toEmbedding := by
  ext i
  simp [sites, relabel]
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- Unnormalized integral of a function of the cut positions in one region. -/
theorem row_sum (m : C → ℕ) (cut : Finset C) (g : Finset (Fin n) → ℝ) :
    (∑ w : Row n m, g (sites cut w.1)) =
    (Fintype.card (Row n m) : ℝ) * draw (rank n (∑ c ∈ cut, m c)) g := by
  let k := ∑ c ∈ cut, m c
  let R := rank n k
  let X (w : Row n m) := sites cut w.1
  have maps (w : Row n m) (_ : w ∈ univ) : X w ∈ R :=
    mem_rank.mpr ((sites_card cut w.1).trans (by rw [w.2]))
  by_cases hp : Nonempty (Row n m)
  · obtain ⟨w⟩ := hp
    let N := (univ.filter fun v => X v = X w).card
    have he (Y : Finset (Fin n)) (hY : Y ∈ R) :
        (univ.filter fun v => X v = Y).card = N := by
      obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq (X w) Y
        ((mem_rank.mp (maps w (mem_univ _))).trans (mem_rank.mp hY).symm)
      symm
      refine card_bij' (fun v _ => relabel m σ v) (fun v _ => relabel m σ.symm v) ?_ ?_ ?_ ?_
      · intro v hv
        have h := (mem_filter.mp hv).2
        exact mem_filter.mpr ⟨mem_univ _, (sites_relabel m σ cut v).trans (by rw [show sites cut v.1 = X w from h,hσ])⟩
      · intro v hv
        have h := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_univ _, (sites_relabel m σ.symm cut v).trans ?_⟩
        rw [show sites cut v.1 = Y from h, ← hσ]
        ext; simp
      · exact fun v _ => (relabel m σ).left_inv v
      · exact fun v _ => (relabel m σ).right_inv v
    have ht : (Fintype.card (Row n m) : ℝ) = (R.card : ℝ) * N := by
      have e := sum_card_fiberwise_eq_card_filter (s := univ) (t := R) (g := X)
      have hs : (univ.filter fun v => X v ∈ R) = univ := filter_true_of_mem maps
      rw [sum_congr rfl he, sum_const, smul_eq_mul, hs, card_univ] at e
      exact_mod_cast e.symm
    have hr : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr ⟨X w, maps w (mem_univ _)⟩
    rw [← sum_fiberwise_of_maps_to' maps g, ht, draw]
    calc
      _ = ∑ Y ∈ R, (N:ℝ) * g Y := sum_congr rfl fun Y hY => by
        rw [sum_const, nsmul_eq_mul, he Y hY]
      _ = _ := by rw [← mul_sum]; change _ = _ * ((∑ i ∈ R, g i) / R.card); field_simp
  · let _ : IsEmpty (Row n m) := not_nonempty_iff.mp hp
    simp

#print axioms sites_card
#print axioms row_sum
end Dasef.Conditional
