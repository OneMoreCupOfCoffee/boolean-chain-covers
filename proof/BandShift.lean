import Designation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Order.Interval.Finset.Fin

/-!
# Restoring the lower ranks and initial hashes from a band schedule

The coordinates are cut and residue for markers, cut and band for blocks.
At cut j the previous blocks contribute t_j w to the rank and the previous
boundaries contribute t_j more. Those same boundaries telescope from the
prescribed initial hash to the current hash, in an arbitrary abelian group.
-/

namespace Dasef.BandShift

open Finset Designation

abbrev Vector (r : ℕ) (A : Type) := (Fin r → ℕ) × (Fin r → A)

variable {r K : ℕ} {A : Type} [AddCommGroup A]

/-- A change at a marker site contributes to one rank and to its own hash. -/
def marker (z : Fin r × A) : Vector r A :=
  (Pi.single z.1 1, Pi.single z.1 z.2)

/-- A change inside a main block contributes only to the rank of its cut. -/
def block (i : Fin r × Fin K) : Vector r A := (Pi.single i.1 1, 0)

/-- Classify a request relative to its own cut, independently of the
requests at other cuts sharing the same slot. -/
def Requested (p : Block) (b t : Fin K) : Prop :=
  match p.request with
  | .earlier _ => b < t
  | .current _ => b = t
  | .later _ => t < b

theorem earlier_steps (p : Block) (b t : Fin K) (w : ℕ)
    (hw : p.w = w) (h : Requested p b t) :
    p.earlierSteps = if b < t then w else 0 := by
  unfold Requested at h
  unfold Block.earlierSteps
  cases he : p.request <;> rw [he] at h
  · change b < t at h
    simp [h, hw]
  · change b = t at h
    simp [h]
  · change t < b at h
    simp [not_lt.mpr h.le]

/-- There are exactly t earlier bands at a cut whose current index is t. -/
theorem previous_total (p : Fin K → Block) (t : Fin K) (w : ℕ)
    (hw : ∀ b, (p b).w = w) (h : ∀ b, Requested (p b) b t) :
    ∑ b, (p b).earlierSteps = t.val * w := by
  have eq (b) := earlier_steps (p b) b t w (hw b) (h b)
  have he : univ.filter (fun b => b < t) = Iio t := by ext; simp
  simp_rw [eq]
  rw [← sum_filter, he, sum_const, Fin.card_Iio, smul_eq_mul]

/-- Extend a schedule for use with natural-number ranges. In a range
ending at t all evaluations up to and including t lie inside Fin K. -/
def readBand (H : Fin K → A) (b : ℕ) : A :=
  if h : b < K then H ⟨b,h⟩ else 0

def increment (H : Fin K → A) (b : ℕ) : A := readBand H (b + 1) - readBand H b

variable [DecidableEq A]

/-- Includes the boundary entering t and excludes the boundary leaving t. -/
def earlierCount (H : Fin K → A) (t : Fin K) (z : A) : ℕ :=
  ((range t.val).filter fun b => increment H b = z).card

variable [Fintype A]

/-- Repeated increments and increments of zero are counted with multiplicity. -/
theorem boundary_count (H : Fin K → A) (t : Fin K) :
    ∑ z, earlierCount H t z = t.val := by
  have h := card_eq_sum_card_fiberwise (s := range t.val) (t := univ) (f := increment H)
    (fun _ _ => mem_univ _)
  exact h.symm.trans (card_range _)

variable [NeZero K]

/-- Sum over residue counts, then telescope along the actual history. -/
theorem boundary_hash (H : Fin K → A) (t : Fin K) :
    ∑ z, earlierCount H t z • z = H t - H 0 := by
  have hm : ∀ b ∈ range t.val, increment H b ∈ univ := fun _ _ => mem_univ _
  have h0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  calc
    _ = ∑ z, ∑ _b ∈ (range t.val).filter (fun b => increment H b = z), z := by
      simp only [sum_const, earlierCount]
    _ = ∑ b ∈ range t.val, increment H b := sum_fiberwise_of_maps_to' hm id
    _ = readBand H t.val - readBand H 0 := sum_range_sub (readBand H) _
    _ = _ := by rw [readBand, readBand, dite_eq_left t.isLt, dite_eq_left h0]; rfl

/-- Initial and target rank/hash vectors use absolute ranks, not differences. -/
def start (base : Fin r → ℕ) (H : Fin r → Fin K → A) : Vector r A :=
  (base, fun j => H j 0)

def target (base : Fin r → ℕ) (H : Fin r → Fin K → A) (t : Fin r → Fin K) (w : ℕ) :
    Vector r A :=
  (fun j => base j + (t j).val * (w + 1), fun j => H j (t j))

private theorem coordinate {B E : Type} [Fintype B] [AddCommMonoid E]
    (n : Fin r × B → ℕ) (v : Fin r × B → E) :
    (∑ z, n z • (Pi.single z.1 (v z) : Fin r → E)) =
      fun j => ∑ b, n (j,b) • v (j,b) := by
  funext j
  rw [Fintype.sum_prod_type, Finset.sum_apply, sum_eq_single j]
  · simp [Finset.sum_apply]
  · intro k _ hkj
    simp [Finset.sum_apply, Pi.single_eq_of_ne hkj.symm]
  · simp

variable (m : Fin r × A → Marker) (p : Fin r × Fin K → Block)
    (g : Constraints (Fin r × A) (Fin r × Fin K) (Vector r A))
    (H : Fin r → Fin K → A) (t : Fin r → Fin K) (w : ℕ)

/-- Both components of the exact displacement, using just the local
request labels, widths and marker multiplicities. -/
theorem schedule_shift
    (hm : g.marker = marker) (hb : g.block = block)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hw : ∀ j b, (p (j,b)).w = w)
    (hp : ∀ j b, Requested (p (j,b)) b (t j)) :
    Constraints.shift m p g =
      (fun j => (t j).val * (w + 1), fun j => H j (t j) - H j 0) := by
  rw [Constraints.shift, hm, hb]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, marker, block]
    rw [coordinate (fun z => (m z).u) (fun _ => 1),
      coordinate (fun i => (p i).earlierSteps) (fun _ => 1)]
    funext j
    have h := previous_total (fun b => p (j,b)) (t j) w (hw j) (hp j)
    simp only [Pi.add_apply, smul_eq_mul, mul_one, hu, boundary_count, h, Nat.mul_add]
    exact Nat.add_comm _ _
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, marker, block,
      smul_zero, sum_const_zero, add_zero]
    rw [coordinate (fun z => (m z).u) (fun z => z.2)]
    funext j
    simp only [hu, boundary_hash]

/-- The completed target data differ from the initial data by exactly the
increment used in Designation.Constraints.restore. -/
theorem target_eq (base : Fin r → ℕ)
    (hm : g.marker = marker) (hb : g.block = block) (hg : g.initial = start base H)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hw : ∀ j b, (p (j,b)).w = w)
    (hp : ∀ j b, Requested (p (j,b)) b (t j)) :
    target base H t w = g.initial + Constraints.shift m p g := by
  rw [schedule_shift m p g H t w hm hb hu hw hp, hg]
  apply Prod.ext
  · rfl
  · funext j
    change H j (t j) = H j 0 + (H j (t j) - H j 0)
    rw [add_sub_cancel]

/-- The physical input is a completed skeleton at the prescribed target
band starts. No extra assumption about the numerical displacement remains. -/
theorem restore (base : Fin r → ℕ) (other : ℕ)
    (hm : g.marker = marker) (hb : g.block = block) (hg : g.initial = start base H)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hw : ∀ j b, (p (j,b)).w = w)
    (hp : ∀ j b, Requested (p (j,b)) b (t j))
    (ha : ∀ z, (m z).u ≤ (m z).a)
    (ht : g.total (fun z => (m z).a) (fun i => (p i).k + (p i).earlierSteps) =
      target base H t w) :
    (g.layer other).allowed (fun z => (m z).a - (m z).u) (fun i => (p i).k) :=
  Constraints.restore m p g other ha (ht.trans (target_eq m p g H t w base hm hb hg hu hw hp))

#print axioms earlier_steps
#print axioms previous_total
#print axioms boundary_count
#print axioms boundary_hash
#print axioms schedule_shift
#print axioms target_eq
#print axioms restore

end Dasef.BandShift
