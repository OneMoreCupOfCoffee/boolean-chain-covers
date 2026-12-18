import Census
import CensusLayout
import RawTail

/-! Exact identity and strict-to-closed comparison for the earlier
likelihood test at fixed current group IDs. -/
noncomputable section
namespace Dasef.Census
open Finset Layers Corner Projection Packing Words Conditional
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite
variable {r K n : ℕ} {A : Type}
  (reg : LayoutMap n r K A) (t : Fin r → Fin K) (w : ℕ) (g : Fin r → Group K)

abbrev Table := Option (Ordinary g) → Letter r → ℕ

def evaluate {C G : Type} [Fintype C] [Fintype G] [DecidableEq G]
    (cls : Fin r → C) (hc : Function.Surjective cls) (pinned : C ↪ G)
    (x : Block (Pinned.Free pinned) C (Fin r) → Letter r → ℕ) : ℝ :=
  ∑ d, weights (Pinned.Free pinned) (Fin r) (Mix.actual cls hc t)
    (Mix.uniformWeight (Mix.Active cls hc t)) d *
    ∏ b, Ratios.factor (x b)
      (Ratios.operation C (M := Mix.actual cls hc t)
        (Mix.op cls (Mix.synced cls hc t) (Mix.now cls hc t) t w) d b)

def stat (T : Table g) : ℝ :=
  evaluate t w (classes g) (onto g) (ids g) (fun b => T (some b))

theorem count_block (u : Word n r) (b : Ordinary g) :
    counts (row g reg) u (some b) = cellCounts reg u (ids g) b := by
  funext c
  unfold counts cellCounts rowCount
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, row_iff]

theorem statistic (u : Word n r) :
    stat t w g (counts (row g reg) u) = Corner.likelihood reg t w g u := by
  exact congrArg (evaluate t w (classes g) (onto g) (ids g)) (funext (count_block reg g u))

variable (m : Letter r → ℕ) (hm : ∑ c, m c = n)
  (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n) (threshold : ℝ)

include hm hsize in
theorem exact_count :
    (∑ u : Row n m, if Corner.likelihood reg t w g u.1 < threshold then (1:ℝ) else 0) =
      (Nat.multinomial univ m : ℝ) *
        ∑ T ∈ tables (size n g) m, if stat t w g T < threshold then weight m T else 0 := by
  have e := expectation (row g reg) (size n g) (row_fit g reg hsize) m hm
    (fun T => if stat t w g T < threshold then (1:ℝ) else 0)
  simpa only [statistic,mul_ite,mul_one,mul_zero] using e

include hm hsize in
theorem bound {p : ℝ}
    (ht : (∑ T ∈ tables (size n g) m,
      if stat t w g T ≤ threshold then weight m T else 0) ≤ p) :
    (∑ u : Row n m, if Corner.likelihood reg t w g u.1 < threshold then (1:ℝ) else 0) ≤
      (Nat.multinomial univ m : ℝ) * p := by
  rw [exact_count reg t w g m hm hsize threshold]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by positivity)
  refine sum_le_sum fun T _ => ?_
  split_ifs with hl hu
  · exact le_rfl
  · exact (hu hl.le).elim
  · unfold weight
    positivity
  · exact le_rfl

#print axioms count_block
#print axioms statistic
#print axioms exact_count
#print axioms bound
end Dasef.Census
