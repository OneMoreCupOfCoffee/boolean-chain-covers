import JointScheduleFibre
import JointScheduleFocus
import JointScheduleRename

/-! A nonzero physical term is read from the very same schedule
indexed by the canonical partition. All identifications use one witness. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner Words
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
  (p : Gross.Prepared r K n T ε) (x : Word n r) (t : Fin r → Fin K)
  (l : Fin r → ℕ)
  (hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l)
  (z : Shared.Universe K n (Shared.part p x))

theorem mask (hne : Shared.test p x t l hv z ≠ 0) :
    let g := Decode.group p.s.reg x
    Decode.accepts (classes g) (onto g) t (ids g) (Decode.rest p.s.reg x)
      (Shared.view g t n z) := by
  let g := Decode.group p.s.reg x
  let d := Shared.view g t n z
  let R := Decode.rest p.s.reg x
  let F := Decode.sample p.s x t l hv
  by_contra h
  apply hne
  exact (Decode.masked_eq (classes g) (onto g) t (ids g) R F d).trans (dite_eq_right h)

theorem synchronized (hne : Shared.test p x t l hv z ≠ 0) :
    Mix.agree (Shared.index (Shared.part p x)) (Shared.surj _) t z.2.1 :=
  (physical_agree (Decode.group p.s.reg x) z t).mp (mask p x t l hv z hne).1

set_option maxHeartbeats 600000 in
theorem accepted (hne : Shared.test p x t l hv z ≠ 0) :
    ∃ a s,
      Decode.plan p.s.reg x t a = plan p.s.reg (Shared.part p x) z x ∧
      Decode.history p.s.reg x t a s = Shared.trajectory (Shared.part p x) z ∧
      History.lock t (Decode.seed p.s.reg x) s = z.1.1.2 ∧
      Shared.test p x t l hv z = Decode.sample p.s x t l hv a s := by
  let g := Decode.group p.s.reg x
  let d := Shared.view g t n z
  let R := Decode.rest p.s.reg x
  let F := Decode.sample p.s x t l hv
  have h := mask p x t l hv z hne
  let a : Decode.State p.s.reg x t :=
    (⟨d.2.1,h.1⟩,Pinned.restrict (ids g) ⟨d.2.2.1,h.2.1⟩,d.1.1)
  let w := Shared.physical g (Decode.Seed n) z
  have hb : (Decode.plan p.s.reg x t a).block = block (Shared.part p x) z := by
    apply DFunLike.ext
    intro i
    exact (focus_assignment (classes g) (onto g) t (ids g) p.s.reg x
      (Decode.perm p.s.reg x) (Decode.seed p.s.reg x) w h i).trans
        (physical_block g z i)
  refine ⟨a,d.1.2,?_,?_,?_,?_⟩
  · exact congrArg (fun b : Index r K ↪ Corner.Group K × Fin r =>
      Plan.mk p.s.reg b Prod.fst x) hb
  · exact (Shared.matches_history (classes g) (onto g) t (Decode.codec r K n) (ids g)
      (Decode.perm p.s.reg x) (Decode.seed p.s.reg x) w h).trans
        (Shared.same g (Decode.codec r K n) z)
  · exact focus_seed (classes g) (onto g) t (ids g) (Decode.perm p.s.reg x)
      (Decode.seed p.s.reg x) w h
  · exact (Decode.masked_eq (classes g) (onto g) t (ids g) R F d).trans (dite_eq_left h)

#print axioms mask
#print axioms synchronized
#print axioms accepted
end Dasef.Joint
