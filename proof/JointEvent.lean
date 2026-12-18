import JointTransfer
import JointSites
import JointMark

/-! For a fixed starting plan and history, the same marker orders and
full chain completions can be queried at any cell. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Chains Dasef.Path
open scoped Classical
variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
    (h : valid d t w l) (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

abbrev Run (d : Plan Ω (Index r K) G R A r) (w : ℕ)
    (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N) :=
  JointMark.World d.mf × Completion (startBlocks d w ω s)

variable [Fintype A]

def density (q : Run d w ω s) :=
  JointMark.mass q.1 * weight (startBlocks d w ω s) q.2

theorem density_nonneg (q : Run d w ω s) : 0 ≤ density d w ω s q :=
  mul_nonneg (JointMark.mass_nonneg _) (weight_nonneg _ _)

variable [DecidableEq A]

theorem density_total : ∑ q, density d w ω s q = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [density,← mul_sum,weight_total,mul_one,JointMark.mass_total]

variable [AddCommGroup A] (H : Fin r → Fin K → A)

def pre (t : Fin r → Fin K) (z : Tag r A) :=
  BandShift.earlierCount (H z.1) (t z.1) z.2

def post (t : Fin r → Fin K) (z : Tag r A) :=
  Path.times H z.1 z.2 (t z.1).val (K-1-(t z.1).val)

def shape (x : Ω → Letter r) :=
  ∀ i, (mainView d x i).card = (selected d i).card + prior t w l i

variable (x : Ω → Letter r)

structure Hit (q : Run d w ω s) : Prop where
  fits : Compatible d x
  ready : allowed d w
  size : shape d t w l x
  markers : ∀ z, (mlow d z).card + (pre H t z + post H t z) ≤ d.mf z ∧
    JointMark.state (mlow d z) (q.1 z) (pre H t z) = markView d x z
  blocks : asks (startBlocks d w ω s) t (mainView d x) q.2.1

def cost :=
  ∑ q, if Hit d t w l ω s H x q then density d w ω s q else 0

theorem cost_nonneg : 0 ≤ cost d t w l ω s H x := by
  exact sum_nonneg fun q _ => by split; exact density_nonneg d w ω s q; exact le_rfl

#print axioms density_nonneg
#print axioms density_total
#print axioms cost_nonneg
end Dasef.Joint
