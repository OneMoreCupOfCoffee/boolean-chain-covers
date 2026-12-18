import JointScheduleBase
import SharedSeen

/-! The initial word fibre depends on the fixed layout, the shared
trajectory at zero and the initial ranks. Any target gives the same set. -/
noncomputable section
namespace Dasef.Joint
open Finset Layout Realization Corner Words
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K]
  (reg : LayoutMap n r K (Decode.Alphabet r K n)) (c : Setoid (Fin r))
  (z : Shared.Universe K n c) (base : Fin r → ℕ)

def initial : Finset (Word n r) :=
  fibre (plan reg c z (fun _ => 0)) (Shared.trajectory c z) base

theorem fibre_eq (y : Word n r) :
    fibre (plan reg c z y) (Shared.trajectory c z) base = initial reg c z base := rfl

theorem fibre_of_history
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)
    (H : Fin r → Fin K → Decode.Alphabet r K n)
    (hd : d.region = reg) (hH : H = Shared.trajectory c z) :
    fibre d H base = initial reg c z base := by
  subst reg H
  rfl

theorem mem_initial (w : Word n r) :
    w ∈ initial reg c z base ↔
      Fibre.initial (Layers.tally w) = base ∧
        Decode.hash reg w = fun j => Shared.trajectory c z j 0 := by
  have hd (i : Fin n) :
      (plan reg c z (fun _ => 0)).residue i = Stamp.residue reg i := by
    unfold Plan.residue Stamp.residue
    rw [show (plan reg c z (fun _ => 0)).region = reg from rfl]
    cases reg i <;> rfl
  have hs : (∑ i, contribution (Stamp.residue reg i) (w i)) =
      (Fibre.initial (Layers.tally w), Decode.hash reg w) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact (Frame.cumulative w).symm
    · rfl
  simp only [initial,fibre,mem_filter,mem_univ,true_and,hd,hs,BandShift.start,Prod.mk.injEq]

theorem nonempty {T ε : ℝ} (p : Gross.Prepared r K n T ε)
    (c : Setoid (Fin r)) (z : Shared.Universe K n c) :
    (initial p.s.reg c z (Fibre.initial p.s.start)).Nonempty := by
  have h := (p.s.norm (plan p.s.reg c z (fun _ => 0)) rfl (Shared.trajectory c z)).1
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp h)

#print axioms fibre_eq
#print axioms fibre_of_history
#print axioms mem_initial
#print axioms nonempty
end Dasef.Joint
