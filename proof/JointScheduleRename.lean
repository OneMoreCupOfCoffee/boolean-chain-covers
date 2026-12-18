import JointScheduleBase

/-! Relabeling classes by the current group IDs leaves every block
of the schedule unchanged, including the earlier and later bands. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner
open scoped Classical
variable {r K n : ℕ} {C D G S : Type}
  (cls : Fin r → C) (hc : Function.Surjective cls)
  (cls' : Fin r → D) (hd : Function.Surjective cls')
  (e : C ≃ D) (he : ∀ i, e (cls i) = cls' i)

theorem rename_assignment (z : Shared.World cls hc K G S) :
    assignment cls' hd (Shared.rename cls hc cls' hd e he K G S z) =
      assignment cls hc z := by
  funext i
  let σ := Mix.extend cls hc z.2.1
  let σ' := Mix.extend cls' hd (Shared.tableEquiv cls hc cls' hd e he K z.2.1)
  have hs : σ' = σ := Shared.extend_eq cls hc cls' hd e he _
  change (z.2.2 (e.symm (cls' i.1),σ' i.1 i.2),
      Schedule.order cls' σ' hd z.1.1.1 (cls' i.1,σ' i.1 i.2) (Schedule.position cls' i.1)) =
    (z.2.2 (cls i.1,σ i.1 i.2),
      Schedule.order cls σ hc z.1.1.1 (cls i.1,σ i.1 i.2) (Schedule.position cls i.1))
  rw [hs,← he,Equiv.symm_apply_apply,← Shared.position_eq cls cls' e he]
  simp only [Schedule.order,← Shared.leader_eq cls hc cls' hd e he]

variable (g : Fin r → Corner.Group K)
  (z : Shared.Universe K n (Setoid.ker g))

theorem physical_block (i : Index r K) :
    assignment (classes g) (onto g) (Shared.physical g (Decode.Seed n) z) i =
      block (Setoid.ker g) z i :=
  congrFun (rename_assignment (Shared.index (Setoid.ker g)) (Shared.surj _) _ (onto g)
    (Setoid.quotientKerEquivRange g) (fun _ => rfl) z) i

theorem physical_agree (t : Fin r → Fin K) :
    Mix.agree (classes g) (onto g) t (Shared.physical g (Decode.Seed n) z).2.1 ↔
    Mix.agree (Shared.index (Setoid.ker g)) (Shared.surj _) t z.2.1 :=
  Shared.agree_eq (Shared.index (Setoid.ker g)) (Shared.surj _) _ (onto g)
    (Setoid.quotientKerEquivRange g) (fun _ => rfl) t z.2.1

#print axioms rename_assignment
#print axioms physical_block
#print axioms physical_agree
end Dasef.Joint
