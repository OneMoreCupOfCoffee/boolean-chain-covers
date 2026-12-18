import JointSchedule
import JointScheduleRead
import JointScheduleSync

/-! A nonzero accepted term determines the target's synchronization,
ordered block assignments and orientation seeds in the canonical world. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner Words
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] {T ε : ℝ}

omit [NeZero (Stamp.modulus r K n)] in
theorem mask_sync (g : Fin r → Corner.Group K) (t : Fin r → Fin K)
    (R : Fin r → Equiv.Perm (Fin r) × Decode.Seed n)
    (z : Shared.Universe K n (Setoid.ker g))
    (h : Decode.accepts (classes g) (onto g) t (ids g) R (Shared.view g t n z)) :
    Mix.agree (Shared.index (Setoid.ker g)) (Shared.surj _) t z.2.1 :=
  (physical_agree g z t).mp h.1

variable [NeZero K] (p : Gross.Prepared r K n T ε) (x : Word n r) (t : Fin r → Fin K)
  (l : Fin r → ℕ)
  (hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l)
  (z : Shared.Universe K n (Shared.part p x))

theorem accepted_hash (hne : Shared.test p x t l hv z ≠ 0) :
    Decode.hash p.s.reg x = History.view (Shared.trajectory (Shared.part p x) z) t := by
  obtain ⟨a,s,_,he,_⟩ := accepted p x t l hv z hne
  rw [← he]
  exact (funext (Decode.current p.s.reg x t a s)).symm

theorem accepted_block (hne : Shared.test p x t l hv z ≠ 0) (j : Fin r) :
    ((Decode.rule p.s.reg x j).1,Decode.seed p.s.reg x j) =
      (block (Shared.part p x) z (j,t j),z.1.1.2 (j,t j)) :=
  recover (Shared.part p x) z t (synchronized p x t l hv z hne) p.s.reg x
    (accepted_hash p x t l hv z hne) j

theorem unique_tuple (hne : Shared.test p x t l hv z ≠ 0) (u : Fin r → Fin K)
    (hu : Decode.hash p.s.reg x = History.view (Shared.trajectory (Shared.part p x) z) u) :
    t = u :=
  view_injective (Shared.part p x) z ((accepted_hash p x t l hv z hne).symm.trans hu)

#print axioms mask_sync
#print axioms accepted_hash
#print axioms accepted_block
#print axioms unique_tuple
end Dasef.Joint
