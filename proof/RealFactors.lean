import Realization
import Ratios

/-!
# Splitting the rank factors of a realized tile

The actual physical word determines the two-letter counts, the lower
rank of each band and the pivot count. Only the selected endpoint or
chain owner can depend on its orientation.
-/

noncomputable section
namespace Dasef.Realization

open Finset Words Layout Designation BandShift Chains
open scoped Classical

variable {r K : ℕ} {Ω G R A : Type} [Fintype Ω]
  (d : Plan Ω (Index r K) G R A r)
  (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ) (h : valid d t w l)

/-- Letter counts in a physical block, including letters outside the active pair. -/
def tally (b : G × R) (c : Letter r) : ℕ :=
  (univ.filter fun x => d.region x = .inr (.inl b) ∧ d.target x = c).card

theorem selected_tally (i : Index r K) :
    (selected d i).card = tally d (d.block i) (left (d.cut i)) :=
  size_selected d i

/-- Exactly the two adjacent letters contribute to the free sites. -/
theorem free_letters (i : Index r K) :
    d.bf i = tally d (d.block i) (left (d.cut i)) +
      tally d (d.block i) (right (d.cut i)) := by
  let sites (c : Letter r) := univ.filter fun x =>
    d.region x = .inr (.inl (d.block i)) ∧ d.target x = c
  have hd : Disjoint (sites (left (d.cut i))) (sites (right (d.cut i))) := by
    refine disjoint_left.mpr fun x hx hy => distinct (d.cut i) ?_
    exact (mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2
  have he : univ.filter (d.main i) = sites (left (d.cut i)) ∪ sites (right (d.cut i)) := by
    ext x
    simp [Plan.main, sites, and_or_left]
  rw [Plan.block_size, he, card_union_of_disjoint hd]
  rfl

/-- The starting subset count, independent of the seed. -/
def f (i : Index r K) : ℝ :=
  ((band d t w l h i).f.choose (band d t w l h i).k : ℝ)

/-- The current request uses the number of intersecting chains. Every
noncurrent request uses the rank size at its specified endpoint. -/
def den (i : Index r K) : ℝ :=
  if i.2 = t i.1 then ((band d t w l h i).count : ℝ)
  else ((d.bf i).choose (selected d i).card : ℝ)

theorem f_nonneg (i : Index r K) : 0 ≤ f d t w l h i := Nat.cast_nonneg _

private theorem endpoint_pos (i : Index r K) :
    0 < ((d.bf i).choose (selected d i).card : ℝ) := by
  have hx : (selected d i).card ≤ d.bf i := by
    simpa only [Fintype.card_fin] using (selected d i).card_le_univ
  exact_mod_cast Nat.choose_pos hx

theorem den_pos (i : Index r K) : 0 < den d t w l h i := by
  unfold den
  split
  · exact_mod_cast (band d t w l h i).count_pos
  · exact endpoint_pos d i

theorem hstart (D : ∀ i, SCD (band d t w l h i).cube) (i : Index r K) :
    (blocks d t w l h D i).starts = f d t w l h i := rfl

/-- The observed number of smaller letters is the upper endpoint count
of every earlier block. The earlier reverse ratio therefore has lower
binomial index equal to that observed number minus w. -/
theorem earlier_ratio (i : Index r K) (hi : i.2 < t i.1) :
    f d t w l h i / den d t w l h i =
      Ratios.factor (tally d (d.block i)) (some (left (d.cut i), right (d.cut i), w)) := by
  have hprior : prior t w l i = w := by simp [prior, offset, hi, hi.ne]
  have hle : w ≤ tally d (d.block i) (left (d.cut i)) := by
    rw [← selected_tally d i, ← hprior]
    exact (h i).1
  rw [den, ite_eq_right hi.ne, Ratios.factor, ite_eq_left hle,
    ← free_letters d i, ← selected_tally d i]
  change ((d.bf i).choose ((selected d i).card - prior t w l i) : ℝ) / _ = _
  rw [hprior]

theorem later_ratio (i : Index r K) (hi : t i.1 < i.2) :
    f d t w l h i / den d t w l h i = 1 := by
  have hprior : prior t w l i = 0 := by simp [prior, offset, not_lt.mpr hi.le, hi.ne']
  rw [den, ite_eq_right hi.ne']
  change ((d.bf i).choose ((selected d i).card - prior t w l i) : ℝ) / _ = 1
  rw [hprior, Nat.sub_zero, div_self (endpoint_pos d i).ne']

/-- The exact reciprocal of the current chain-count multiplier. -/
def currentProduct : ℝ :=
  ∏ j, f d t w l h (j,t j) / (band d t w l h (j,t j)).count

/-- The product of binomial likelihood factors on all earlier physical blocks. -/
def earlierProduct : ℝ :=
  ∏ i ∈ univ.filter (fun i : Index r K => i.2 < t i.1),
    Ratios.factor (tally d (d.block i)) (some (left (d.cut i), right (d.cut i), w))

/-- The exact product decomposition needed for the one-sided tile average. -/
theorem hprod : (∏ i, f d t w l h i / den d t w l h i) =
    currentProduct d t w l h * earlierProduct d t w := by
  let c (i : Index r K) := f d t w l h i / (band d t w l h i).count
  have hc : (∏ i : Index r K, if i.2 = t i.1 then c i else 1) = currentProduct d t w l h := by
    rw [Fintype.prod_prod_type]
    simp [currentProduct, c]
  rw [← hc, earlierProduct, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy i.2 (t i.1) with hi | hi | hi
  · rw [earlier_ratio d t w l h i hi, ite_eq_right hi.ne, ite_eq_left hi, one_mul]
  · rw [ite_eq_left hi, ite_eq_right (not_lt.mpr hi.ge), mul_one, den, ite_eq_left hi]
  · rw [later_ratio d t w l h i hi, ite_eq_right hi.ne', ite_eq_right (not_lt.mpr hi.le),
      one_mul]

/-- Pinned current blocks give the same current product for two schedules
with the same word, region map and cut assignment. -/
theorem currentProduct_eq (d' : Plan Ω (Index r K) G R A r) (h' : valid d' t w l)
    (hr : d.region = d'.region) (hu : d.target = d'.target)
    (hcut : d.cut = d'.cut) (hb : ∀ j, d.block (j,t j) = d'.block (j,t j)) :
    currentProduct d t w l h = currentProduct d' t w l h' := by
  have htally (b : G × R) (c : Letter r) : tally d b c = tally d' b c := by
    rw [tally, tally, hr, hu]
  unfold currentProduct
  refine prod_congr rfl fun j _ => ?_
  have he : band d t w l h (j,t j) = band d' t w l h' (j,t j) := by
    unfold band
    congr 1
    · rw [free_letters, free_letters d', htally, htally, hb j, hcut]
    · rw [selected_tally, selected_tally d', htally, hb j, hcut]
  rw [f, f, he]

#print axioms selected_tally
#print axioms free_letters
#print axioms f_nonneg
#print axioms den_pos
#print axioms hstart
#print axioms earlier_ratio
#print axioms later_ratio
#print axioms hprod
#print axioms currentProduct_eq

end Dasef.Realization

