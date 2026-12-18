import SharedTrace
import SharedClass
import PartitionIndex

/-! Use a single class type for all targets with the same partition. -/
noncomputable section
namespace Dasef.Shared
open Layout Restriction
open scoped Classical
variable {r K : ℕ} {C D G S A : Type}
  (cls : Fin r → C) (hc : Function.Surjective cls)
  (cls' : Fin r → D) (hd : Function.Surjective cls')
  (e : C ≃ D) (he : ∀ i, e (cls i) = cls' i)

def rename (K : ℕ) (G S : Type) : World cls hc K G S ≃ World cls' hd K G S :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (tableEquiv cls hc cls' hd e he K)
    (Equiv.embeddingCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)))

theorem consistent (codec : History.Component r G S ≃ A) (z : World cls hc K G S) :
    markers cls' hd codec (rename cls hc cls' hd e he K G S z) = markers cls hc codec z := by
  funext j k
  change codec (z.2.2 (e.symm (cls' j),Mix.extend cls' hd
      (tableEquiv cls hc cls' hd e he K z.2.1) j k),z.1.1.1 (j,k),z.1.1.2 (j,k)) = _
  rw [extend_eq,← he j,Equiv.symm_apply_apply]
  rfl

def index (p : Setoid (Fin r)) := Quotient.mk p

theorem surj (p : Setoid (Fin r)) : Function.Surjective (index p) :=
  Quotient.mk_surjective

abbrev Space (p : Setoid (Fin r)) (K : ℕ) (G S : Type) :=
  World (index p) (surj p) K G S

variable (g : Fin r → Corner.Group K)

def physical (S : Type) : Space (Setoid.ker g) K (Corner.Group K) S ≃
    World (Corner.classes g) (Corner.onto g) K (Corner.Group K) S :=
  rename _ (surj _) _ (Corner.onto g) (Setoid.quotientKerEquivRange g)
    (fun _ => rfl) K _ _

theorem same (codec : History.Component r (Corner.Group K) S ≃ A)
    (z : Space (Setoid.ker g) K (Corner.Group K) S) :
    markers (Corner.classes g) (Corner.onto g) codec (physical g S z) =
      markers (index (Setoid.ker g)) (surj _) codec z :=
  consistent _ (surj _) _ (Corner.onto g) (Setoid.quotientKerEquivRange g)
    (fun _ => rfl) codec z

#print axioms consistent
#print axioms surj
#print axioms same
end Dasef.Shared
