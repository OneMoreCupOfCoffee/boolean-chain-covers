import BandShift
import WordSites
import Mathlib.Data.Finset.Sort

/-! A deterministic witness at the start of the band. Trim only the active
current coordinates. Their new subsets need not lie on the designated chains. -/

namespace Dasef.BandShift

open Finset Designation Words

variable {r K : ℕ} {A Ω F : Type}

/-- Only the current band at each cut has a variable offset. -/
def offset (t : Fin r → Fin K) (d : Fin r → ℕ) (i : Fin r × Fin K) : ℕ :=
  if i.2 = t i.1 then d i.1 else 0

/-- The first k selected local indices provide a concrete subset, regardless
of which orientation was used to decompose the free block. -/
def trim {f : ℕ} (s : Finset (Fin f)) (k : ℕ) : Finset (Fin f) :=
  (s.sort.take k).toFinset

private theorem trim_sub {f : ℕ} (s : Finset (Fin f)) (k : ℕ) : trim s k ⊆ s := by
  intro i hi
  unfold trim at hi
  rw [List.mem_toFinset] at hi
  rw [← s.mem_sort (· ≤ ·)]
  exact (List.take_sublist k s.sort).subset hi

private theorem trim_card {f : ℕ} (s : Finset (Fin f)) (k : ℕ) (hk : k ≤ s.card) :
    (trim s k).card = k := by
  have h := (List.take_sublist k s.sort).nodup (s.sort_nodup (· ≤ ·))
  rw [trim, List.toFinset_card_of_nodup h, List.length_take, length_sort, min_eq_left hk]

variable {m : Fin r × A → Marker} {p : Fin r × Fin K → Block}
    (a : Atlas Ω F r A m p)

/-- The completed word keeps all marker choices intact and trims every
main block to its required count at the current band start. -/
def complete (u : Ω → Letter r) : Ω → Letter r :=
  a.pack ((a.read u).1,
    fun i => trim ((a.read u).2 i) ((p i).k + (p i).earlierSteps))

/-- No membership in the original tile is required of this new word.
Noncurrent blocks agree exactly, even when other cuts share their slot. -/
theorem complete_spec (u : Ω → Letter r) (t : Fin r → Fin K) (d : Fin r → ℕ)
    (hc : ∀ i, ((a.read u).2 i).card = (p i).k + (p i).earlierSteps + offset t d i) :
    a.matchesWord (complete a u) ∧ (a.read (complete a u)).1 = (a.read u).1 ∧
    (∀ i, (a.read (complete a u)).2 i ⊆ (a.read u).2 i) ∧
    (∀ i, i.2 ≠ t i.1 → (a.read (complete a u)).2 i = (a.read u).2 i) ∧
    (∀ i, ((a.read (complete a u)).2 i).card = (p i).k + (p i).earlierSteps) := by
  have hcard (i) : (trim ((a.read u).2 i) ((p i).k + (p i).earlierSteps)).card =
      (p i).k + (p i).earlierSteps :=
    trim_card _ _ (by rw [hc]; exact Nat.le_add_right _ _)
  unfold complete
  rw [a.read_pack]
  refine ⟨a.pack_matches _, rfl, fun _ => trim_sub _ _, ?_, hcard⟩
  intro i hi
  apply eq_of_subset_of_card_le (trim_sub _ _)
  rw [hcard, hc, offset, ite_eq_right hi, add_zero]

variable [AddCommGroup A]

private theorem extra (t : Fin r → Fin K) (d : Fin r → ℕ) :
    ∑ i, offset t d i • block (A := A) i = (d, 0) := by
  have h (j : Fin r) :
      ∑ b, offset t d (j,b) • block (A := A) (j,b) =
        d j • block (A := A) (j,t j) := by
    rw [sum_eq_single (t j)]
    · simp [offset]
    · intro b _ hb
      simp [offset, hb]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  apply Prod.ext
  · funext j
    simp [block, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [block, Prod.snd_sum]

/-- Starting from arbitrary active counts, the current offsets change the
ranks by d componentwise and leave the complete hash vector unchanged. -/
theorem total_offset [Fintype A]
    (g : Constraints (Fin r × A) (Fin r × Fin K) (Vector r A))
    (hb : g.block = block) (t : Fin r → Fin K) (d : Fin r → ℕ)
    (x : Fin r × A → ℕ) (y : Fin r × Fin K → ℕ) :
    g.total x (fun i => y i + offset t d i) = g.total x y + (d, 0) := by
  simp only [Constraints.total, hb, add_nsmul, sum_add_distrib, extra, add_assoc]

#print axioms complete_spec
#print axioms total_offset

end Dasef.BandShift
