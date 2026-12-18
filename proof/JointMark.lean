import JointMarkLaw

/-! Independent physical permutations at each marker give a single finite
sample space. All targets, checkpoints and cut orders can be tested on it. -/
noncomputable section
namespace Dasef.JointMark
open Finset Designation
variable {Z : Type} [Fintype Z]

abbrev World (f : Z → ℕ) := ∀ z, Order (f z)

def mass {f : Z → ℕ} (ω : World f) : ℝ := ∏ z, weight (ω z)

theorem mass_nonneg {f : Z → ℕ} (ω : World f) : 0 ≤ mass ω :=
  prod_nonneg (fun z _ => weight_nonneg (ω z))

variable [DecidableEq Z]

theorem mass_total (f : Z → ℕ) : (∑ ω : World f, mass ω) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun z : Z => @weight (f z))]
  simp only [weight_total,prod_const_one]

def probability (f : Z → ℕ) (X A : ∀ z, Finset (Fin (f z))) (u v : Z → ℕ) : ℝ :=
  ∑ ω : World f, if ∀ z, (X z).card + (u z + v z) ≤ f z ∧
      state (X z) (ω z) (u z) = A z then mass ω else 0

theorem probability_eq (f : Z → ℕ) (X A : ∀ z, Finset (Fin (f z))) (u v : Z → ℕ) :
    probability f X A u v = ∏ z, (Marker.mk (f z) (A z) (u z) (v z)).mass (X z) := by
  let G := fun z (π : Order (f z)) =>
    if (X z).card + (u z + v z) ≤ f z ∧ state (X z) π (u z) = A z then weight π else 0
  have he (ω : World f) :
      (if ∀ z, (X z).card + (u z + v z) ≤ f z ∧ state (X z) (ω z) (u z) = A z
        then mass ω else 0) = ∏ z, G z (ω z) := by
    split
    next h =>
      exact prod_congr rfl fun z _ => (ite_eq_left (h z)).symm
    next h =>
      obtain ⟨z,hz⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ z) (ite_eq_right hz : G z (ω z) = 0)).symm
  unfold probability
  rw [sum_congr rfl (fun ω _ => he ω), ← Fintype.prod_sum G]
  exact prod_congr rfl fun z _ => law (X z) (A z) (u z) (v z)

theorem follow (m : Z → Marker) (before after : List Z)
    (hu : ∀ z, before.count z = (m z).u) (hv : ∀ z, after.count z = (m z).v)
    (X : MarkerState m) :
    Path.follow m before after X = probability (fun z => (m z).f) X (fun z => (m z).A)
      (fun z => (m z).u) (fun z => (m z).v) := by
  rw [Path.marker_law m before after hu hv X, probability_eq]

theorem fixed (f : Z → ℕ) (X A : ∀ z, Finset (Fin (f z))) (u v : Z → ℕ)
    (before after : List Z) (hu : ∀ z, before.count z = u z) (hv : ∀ z, after.count z = v z) :
    Path.follow (fun z => Marker.mk (f z) (A z) (u z) (v z)) before after X =
      probability f X A u v :=
  follow (fun z => Marker.mk (f z) (A z) (u z) (v z)) before after hu hv X

#print axioms mass_nonneg
#print axioms mass_total
#print axioms probability_eq
#print axioms follow
#print axioms fixed
end Dasef.JointMark
