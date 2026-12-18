import SharedSlot
import SharedSwap

/-! One uniform schedule space, independent of the cell. The last
vector of Swap is auxiliary. It only replaces the unused components
of the tables in the masked formula. -/
noncomputable section
namespace Dasef.Shared
open Layout Schedule Restriction Realization
open scoped Classical
variable {C G S : Type} {r K : ℕ} [Fintype C]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)

abbrev World (K : ℕ) (G S : Type) :=
  Swap r K S × Mix.Table cls hc K × (C × Fin K ↪ G)

def focus (G S : Type) : World cls hc K G S ≃ Decode.Draw cls hc t G S where
  toFun z := ((exchange t z.1).1,z.2.1,expose cls hc t G z.2.2,(exchange t z.1).2)
  invFun d := (exchange t (d.1,d.2.2.2),d.2.1,(expose cls hc t G).symm d.2.2.1)
  left_inv z := by simp only [Prod.mk.eta,exchange_exchange,Equiv.symm_apply_apply]
  right_inv d := by simp only [exchange_exchange,Equiv.apply_symm_apply]

def agree (pinned : C ↪ G) (rest : Fin r → Equiv.Perm (Fin r) × S)
    (z : World cls hc K G S) : Prop :=
  Mix.agree cls hc t z.2.1 ∧ (∀ c, z.2.2 (c,Mix.now cls hc t c) = pinned c) ∧
    (fun j => (z.1.1.1 (j,t j),z.1.1.2 (j,t j))) = rest

theorem observed (pinned : C ↪ G) (rest : Fin r → Equiv.Perm (Fin r) × S)
    (z : World cls hc K G S) :
    Decode.accepts cls hc t pinned rest (focus cls hc t G S z) ↔
      agree cls hc t pinned rest z := by
  rfl

variable [Fintype G] [Fintype S]

theorem reindex (F : Decode.Draw cls hc t G S → ℝ) :
    mean (fun z => F (focus cls hc t G S z)) = mean F :=
  mean_equiv (focus cls hc t G S) F

#print axioms observed
#print axioms reindex
end Dasef.Shared
