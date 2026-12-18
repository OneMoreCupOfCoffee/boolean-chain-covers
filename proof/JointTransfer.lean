import JointAsk
import JointKernel

/-! Generic transfer from a pointwise designation test to a sampler
with its geometry reconstructed from the initial observation. -/
noncomputable section
namespace Dasef.Joint
open Finset Chains Designation Dasef.Path Realization
open scoped Classical
variable {r K : ℕ}

def blockProb (P : Ix r K → Block) (t : Fin r → Fin K) (Y : BlockState P) :=
  ∑ z, weight P z * if asks P t Y z.1 then 1 else 0

theorem transfer {P Q : Ix r K → Block} (t : Fin r → Fin K)
    {Y : BlockState P} {U : BlockState Q}
    (h : P = Q) (hu : HEq Y U) : blockProb P t Y = blockProb Q t U := by
  subst Q
  rw [eq_of_heq hu]

theorem block_nonneg (P : Ix r K → Block) (t : Fin r → Fin K) (Y : BlockState P) :
    0 ≤ blockProb P t Y := by
  apply sum_nonneg
  intro z _
  exact mul_nonneg (weight_nonneg _ _) (by split <;> simp)

theorem match_sample (P Q : Ix r K → Block) (t : Fin r → Fin K)
    (Y X : BlockState P) (U : BlockState Q)
    (hc : ∀ i, (X i).card = (P i).k)
    (h : clear P = Q) (hu : HEq Y U) :
    tileDraw P t Y X = blockProb Q t U :=
  (draw_eq P t Y X hc).trans (transfer (P:=clear P) t (Y:=Y) (U:=U) h hu)

theorem predict (P : Ix r K → Block) (t : Fin r → Fin K) (Y : BlockState P)
    (z : Completion P) (hz : 0 < weight P z) (ha : asks P t Y z.1)
    (j : Fin r) (k : Fin K) (hk : k ≠ t j) :
    let i := (j,k)
    Y i = Chains.initial (z.2 i) ((P i).k + if k < t j then (P i).w else 0) := by
  obtain ⟨hl,hu,_⟩ := support P z hz (j,k)
  have h := ha (j,k)
  dsimp only [accepts] at h
  rcases lt_or_gt_of_ne hk with he|he
  · rw [ite_eq_left he] at h
    dsimp only
    rw [ite_eq_left he,hu,h]
  · rw [ite_eq_right (not_lt.mpr he.le),ite_eq_left he] at h
    dsimp only
    rw [ite_eq_right (not_lt.mpr he.le),add_zero,hl,h]

#print axioms transfer
#print axioms block_nonneg
#print axioms match_sample
#print axioms predict
end Dasef.Joint
