import JointScheduleHash
import JointEvent

/-! A probability law on one common finite space. Schedules, starts
and completions are sampled before a cell, tile or representative
is specified. A start that cannot complete produces no incidences. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Corner Gross
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (c : Setoid (Fin r))

abbrev WorldAt (z : Shared.Universe K n c) (y : Word n r) :=
  Run (plan p.s.reg c z y) (Decode.width T K n) p.s.table z.1.1.2

instance finiteWorld (z : Shared.Universe K n c) (y : Word n r) : Fintype (WorldAt p c z y) :=
  inferInstanceAs (Fintype (Run (plan p.s.reg c z y) (Decode.width T K n) p.s.table z.1.1.2))

abbrev Outcome := Σ z : Shared.Universe K n c, Σ y : Word n r, WorldAt p c z y

instance finiteOutcome : Fintype (Outcome p c) := by
  unfold Outcome
  infer_instance

def startMass (z : Shared.Universe K n c) (y : Word n r) :=
  Block.point (initial p.s.reg c z (Fibre.initial p.s.start)) y

def runMass (z : Shared.Universe K n c) (y : Word n r) (q : WorldAt p c z y) :=
  density (plan p.s.reg c z y) (Decode.width T K n) p.s.table z.1.1.2 q

def mass (o : Outcome p c) :=
  Mix.uniformWeight (Shared.Universe K n c) o.1 *
    (startMass p c o.1 o.2.1 * runMass p c o.1 o.2.1 o.2.2)

omit [NeZero K] in
theorem run_nonneg (z : Shared.Universe K n c) (y : Word n r) (q : WorldAt p c z y) :
    0 ≤ runMass p c z y q := density_nonneg _ _ _ _ q

theorem positive (o : Outcome p c) : 0 ≤ mass p c o :=
  mul_nonneg (Mix.uniform_nonneg _)
    (mul_nonneg (Block.point_nonneg _ _) (run_nonneg p c _ _ _))

theorem start_total (z : Shared.Universe K n c) :
    ∑ y, startMass p c z y = 1 := by
  simpa only [startMass,mul_one,draw_const (nonempty p c z)] using
    Path.point_draw (initial p.s.reg c z (Fibre.initial p.s.start)) (fun _ => 1)

omit [NeZero K] in
theorem run_total (z : Shared.Universe K n c) (y : Word n r) :
    ∑ q, runMass p c z y q = 1 :=
  density_total (plan p.s.reg c z y) (Decode.width T K n) p.s.table z.1.1.2

theorem total : ∑ o, mass p c o = 1 := by
  rw [Fintype.sum_sigma,← Shared.normalized p c]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_sigma]
  simp only [mass,← mul_sum,run_total,mul_one,start_total]

theorem useful (o : Outcome p c) (ho : 0 < mass p c o) :
    o.2.1 ∈ initial p.s.reg c o.1 (Fibre.initial p.s.start) ∧
      0 < runMass p c o.1 o.2.1 o.2.2 := by
  have hh := pos_of_mul_pos_right ho (Mix.uniform_nonneg _)
  refine ⟨?_,pos_of_mul_pos_right hh (Block.point_nonneg _ _)⟩
  by_contra he
  have h0 : startMass p c o.1 o.2.1 = 0 := ite_eq_right he
  rw [h0,zero_mul] at hh
  exact (lt_irrefl _ hh)

#print axioms run_nonneg
#print axioms positive
#print axioms start_total
#print axioms run_total
#print axioms total
#print axioms useful
end Dasef.Joint
