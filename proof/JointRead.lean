import JointMeasure
import JointCore

/-! Read a nonzero test from the one history, including the physical
orientation seed locked to the observed member. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Layout Designation Realization Corner Gross
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (c : Setoid (Fin r))

variable (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ)

def fromStart (z : Shared.Universe K n c) (y : Word n r) :=
  cost (plan p.s.reg c z y) t (Decode.width T K n) l
    p.s.table z.1.1.2 (Shared.trajectory c z) x

set_option maxHeartbeats 750000 in
theorem read_price
    (hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l)
    (z : Shared.Universe K n (Shared.part p x)) (hne : Shared.test p x t l hv z ≠ 0) :
    Shared.test p x t l hv z =
      draw (initial p.s.reg (Shared.part p x) z (Fibre.initial p.s.start))
        (fromStart p (Shared.part p x) x t l z) := by
  obtain ⟨a,s,hplan,hH,hlock,he⟩ := accepted p x t l hv z hne
  let d := Decode.plan p.s.reg x t a
  let H := Decode.history p.s.reg x t a s
  let L := fibre d H (Fibre.initial p.s.start)
  have ho : Decode.sample p.s x t l hv a s =
      probe d t (Decode.width T K n) l (hv a) p.s.table
        (History.lock t (Decode.seed p.s.reg x) s) H L :=
    probe_lock d t (Decode.width T K n) l (hv a) p.s.table s H L (Decode.seed p.s.reg x)
  have hf := fibre_of_history p.s.reg (Shared.part p x) z (Fibre.initial p.s.start) d H rfl hH
  obtain ⟨h',hp⟩ := probe_replace d t (Decode.width T K n) l (hv a) p.s.table
    (History.lock t (Decode.seed p.s.reg x) s) H L _ _ _ _ hplan hH hf hlock
  exact he.trans (ho.trans (hp.trans (marginal _ _ _ _ h' _ _ _ _)))

#print axioms read_price
end Dasef.Joint
