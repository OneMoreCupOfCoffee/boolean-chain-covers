import SharedSwap
import LayoutHistory

/-! Reinserting the exchanged current vector exactly recovers both
original tables. The conditional test can therefore use every slot. -/
noncomputable section
namespace Dasef.Shared
open Layout

variable {r K : ℕ} {S : Type} (t : Fin r → Fin K) (z : Swap r K S)

theorem recover_keep :
    Packing.keep t (fun j => ((exchange t z).2 j).1) (exchange t z).1.1 = z.1.1 :=
  congrArg (fun y : Swap r K S => y.1.1) (exchange_exchange t z)

theorem recover_lock :
    History.lock t (fun j => ((exchange t z).2 j).2) (exchange t z).1.2 = z.1.2 := by
    funext i
    obtain ⟨j,k⟩ := i
    by_cases h : k = t j
    · subst k
      rw [History.lock,ite_eq_left rfl,exchange_vector_apply]
    · rw [History.lock,ite_eq_right h]
      exact (exchange_other t z (j,k) h).2

theorem recover_fixed {fixed : Fin r → Equiv.Perm (Fin r)} {seeds : Fin r → S}
    (h : (exchange t z).2 = fun j => (fixed j,seeds j)) :
    Packing.keep t fixed (exchange t z).1.1 = z.1.1 ∧
      History.lock t seeds (exchange t z).1.2 = z.1.2 := by
  have hp := recover_keep t z
  have hs := recover_lock t z
  rw [h] at hp hs
  exact ⟨hp,hs⟩

#print axioms recover_keep
#print axioms recover_lock
#print axioms recover_fixed
end Dasef.Shared
