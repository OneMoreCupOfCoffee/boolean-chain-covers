import BandShift
import MarkerPath

/-! For each cut the boundary list splits at the target. The boundary
entering that band has already occurred. Even a zero increment consumes
one position. Counts are derived from the ordered lists. -/
noncomputable section
namespace Dasef.Path
open Finset BandShift

variable {r K : ℕ} {A : Type} [AddCommGroup A] [DecidableEq A]
  (H : Fin r → Fin K → A) (t : Fin r → Fin K)

def segment (j : Fin r) (b n : ℕ) : List (Fin r × A) :=
  (List.range n).map fun x => (j, increment (H j) (b+x))

def past := (List.finRange r).flatMap fun j => segment H j 0 (t j).val
def future := (List.finRange r).flatMap fun j => segment H j (t j).val (K-1-(t j).val)

omit [DecidableEq A] in
theorem split_order (j : Fin r) :
    segment H j 0 (t j).val ++ segment H j (t j).val (K-1-(t j).val) =
      segment H j 0 (K-1) := by
  have e : (t j).val + (K-1-(t j).val) = K-1 := by omega
  have hp (a b : ℕ) : segment H j 0 (a+b) = segment H j 0 a ++ segment H j a b := by
    simp [segment, List.range_add, List.map_map, Function.comp_def, add_comm]
  exact (hp _ _).symm.trans (congrArg (segment H j 0) e)

def times (j : Fin r) (z : A) (b n : ℕ) : ℕ :=
  ((range n).filter fun x => increment (H j) (b+x) = z).card

theorem segment_count (j k : Fin r) (z : A) (b n : ℕ) :
    (segment H j b n).count (k,z) = if j = k then times H j z b n else 0 := by
  induction n with
  | zero => simp [segment, times]
  | succ n ih =>
    have hn : segment H j b (n+1) = segment H j b n ++ [(j,increment (H j) (b+n))] := by
      simp [segment,List.range_succ]
    rw [hn,List.count_append,ih]
    by_cases hj : j = k
    · subst k
      have hx : n ∉ (range n).filter (fun x => increment (H j) (b+x) = z) := by simp
      by_cases hz : increment (H j) (b+n) = z
      · simp [times, range_add_one, filter_insert, hz, card_insert_of_notMem hx]
      · simp [times, range_add_one, filter_insert, hz]
    · simp [hj]

theorem flat_count (b n : Fin r → ℕ) (cuts : List (Fin r)) (hc : cuts.Nodup)
    (k : Fin r) (z : A) :
    (cuts.flatMap fun j => segment H j (b j) (n j)).count (k,z) =
       if k ∈ cuts then times H k z (b k) (n k) else 0 := by
  induction cuts with
  | nil => simp
  | cons j js ih =>
    have h := List.nodup_cons.mp hc
    rw [List.flatMap_cons, List.count_append, segment_count, ih h.2]
    by_cases h' : j = k
    · subst k
      simp [h.1]
    · simp [h',Ne.symm h']

theorem past_count (j : Fin r) (z : A) :
    (past H t).count (j,z) = earlierCount (H j) (t j) z := by
  have h := flat_count H (fun _ => 0) (fun i => (t i).val) (List.finRange r)
    (List.nodup_finRange _) j z
  simpa [past,times,earlierCount] using h

theorem future_count (j : Fin r) (z : A) :
    (future H t).count (j,z) = times H j z (t j).val (K-1-(t j).val) := by
  have h := flat_count H (fun i => (t i).val) (fun i => K-1-(t i).val) (List.finRange r)
    (List.nodup_finRange _) j z
  simpa [future] using h

#print axioms split_order
#print axioms segment_count
#print axioms flat_count
#print axioms past_count
#print axioms future_count
end Dasef.Path
