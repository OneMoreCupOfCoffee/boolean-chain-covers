import BufferWindows
import LayerBound

/-! One curvature budget and one atypical mass work for all group
tuples. Neither depends on the allocation of the earlier moves. -/
noncomputable section
namespace Dasef.Buffer
open Geometry Corner Words Filter Topology Finset Real

def dim (r B : ℕ) : ℕ := r*B*(r+1) + ((r+1)+(r+1))
def coeff (r B : ℕ) (T : ℝ) : ℝ :=
  (dim r B:ℝ)*(2*(jump r T)^2/(lower r B)^2)
def delta (r B : ℕ) (T : ℝ) (n : ℕ) := coeff r B T / x n
def eta (r n : ℕ) := ((r:ℝ)+1)/(x n)^4

variable {I : Type} [Fintype I] {r B n d K : ℕ} {T : ℝ}

theorem error_limit (r B : ℕ) (T : ℝ) :
    Tendsto (delta r B T) atTop (𝓝 0) ∧ Tendsto (eta r) atTop (𝓝 0) :=
  And.comm.mp (Envelopes.vanishing x_limit ((r:ℝ)+1) (coeff r B T))

theorem delta_nonneg (r B : ℕ) (T : ℝ) (n : ℕ) : 0 ≤ delta r B T n := by
  unfold delta coeff x
  positivity

omit [Fintype I] in
theorem radius_nonneg (j : Index I (Letter r) (Letter r)) (n : ℕ) :
    0 ≤ radius n j := by
  rcases j with j|j|j <;> simp only [radius,Sum.elim_inl,Sum.elim_inr] <;>
    unfold x <;> positivity

variable (s : Space r B n d T) (hi : Fintype.card I = r*B)

include s in
theorem zpos (j : Letter r) : 0 < special r B n j := by
  have hx := s.wide.one
  have hp : 0 < x n := by linarith
  exact div_pos (lt_of_lt_of_le (by positivity) s.lo) (by positivity)

include s hi in
theorem budget :
    (∑ j : Index I (Letter r) (Letter r),
        2*(jump r T * √(n:ℝ))^2 * radius n j /
          (mean (main r B n) (special r B n) j)^2) ≤ delta r B T n := by
  have hd : Fintype.card (Index I (Letter r) (Letter r)) = dim r B := by
    simp only [Index,Letter,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hi,dim]
  rw [← ten,delta,coeff,← hd]
  exact Envelopes.budget s.wide.one (lower_pos s.hr s.hb) _ _
    (reference s.hr s.hb hi s.lo s.wide.one)

include hi in
theorem loss (n : ℕ) (hn : 0 < n) :
    LayerBound.lost (Letter r) (rows (I:=I) r B n) (x n^12) = eta r n := by
  rw [LayerBound.lost, sum_rows hi, Fintype.card_fin, Nat.cast_succ]
  exact (congrArg (fun v : ℝ => ((r:ℝ)+1)*v/(x n^12)^2) (twenty n).symm).trans
    (Envelopes.lost_eq (show 0 < x n by unfold x; positivity) _)

include s hi in
theorem all_centers (hk : 0 < K) (t : Fin r → Fin K) (m : Letter r → ℕ)
    (hm : ∑ c, m c = n) (hr : ranksAt T n t m)
    (u : Letter r → ℤ) (hu : ∀ i, |(u i:ℝ)| ≤ jump r T * √(n:ℝ))
    (k : ℕ) (hkd : k ≤ d) (m' : Letter r → ℕ)
    (he : ∀ i, (m' i:ℤ) = (m i:ℤ) + k*u i) (j : Index I (Letter r) (Letter r)) :
    x n^12 + |Typical.centerState (rows r B n) m' j -
       mean (main r B n) (special r B n) j| + d*(jump r T*√(n:ℝ)) ≤
       radius n j - ((d:ℝ)+2)*(jump r T*√(n:ℝ)) := by
  refine windows s hi m' ?_ j
  intro i
  have h := translated t m u s.wide hk s.ht hm hr hu k hkd i
  rw [← he i, Int.cast_natCast] at h
  exact h

#print axioms error_limit
#print axioms delta_nonneg
#print axioms radius_nonneg
#print axioms zpos
#print axioms budget
#print axioms loss
#print axioms all_centers
end Dasef.Buffer
