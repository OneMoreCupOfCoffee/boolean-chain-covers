import CornerPrice

/-! Transfer the price of both exceptional families to word counts.
Only an injection of the disjoint skeleton products is required. -/
noncomputable section
namespace Dasef.Corner
open Finset Chains
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A]

abbrev Choices (b : I → Band) (c : I → Bool) :=
  ∀ j, ↥((b j).cube.powersetCard (rank (b j) (c j)))

theorem choices_card (b : I → Band) (c : I → Bool) :
    (Fintype.card (Choices b c) : ℝ) = words b c := by
  unfold Choices words size
  rw [Fintype.card_pi, Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_coe, card_powersetCard, Band.cube_card]

variable (B : A → I → Band)
abbrev Corners (c : I → Bool) := Σ a, Choices (B a) c

/-- A corner test can be on an arbitrary ambient space of words. -/
theorem transfer {W : Type} [Fintype W] (c : I → Bool) (put : Corners B c ↪ W)
    (E : A → Prop) (test : W → Prop) [DecidablePred E] [DecidablePred test]
    (witness : ∀ a, E a → ∀ z, test (put ⟨a,z⟩)) :
    (∑ a, if E a then words (B a) c else 0) ≤
      ∑ w : W, if test w then (1:ℝ) else 0 := by
  let g (w : W) := if test w then (1:ℝ) else 0
  have hp (w) : 0 ≤ g w := by unfold g; split <;> norm_num
  calc
    _ ≤ ∑ x : Corners B c, g (put x) := by
      rw [Fintype.sum_sigma]
      refine sum_le_sum fun a _ => ?_
      split
      next h =>
        rw [← choices_card]
        simp only [g, witness a h, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one, le_refl]
      next => exact sum_nonneg fun _ _ => hp _
    _ = ∑ w ∈ univ.map put, g w := (sum_map _ _ _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hp w

def bill (E : A → Prop) (θ : ℝ) :=
  ∑ a, if E a ∨ (1+θ) * words (B a) (fun _ => false) < tiles (B a)
    then tiles (B a) else 0

set_option maxHeartbeats 650000 in
theorem cell {W : (I → Bool) → Type} [∀ c, Fintype (W c)]
    (put : ∀ c, Corners B c ↪ W c) (E : A → Prop)
    (early : W (fun _ => false) → Prop) (current : ∀ c, W c → Prop)
    [DecidablePred early] [∀ c, DecidablePred (current c)]
    {D γ θ L R : ℝ}
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hD : 0 ≤ D)
    (hr : (Fintype.card I : ℝ)*γ ≤ θ/2)
    (hs : ∀ a i, narrow (B a i) D γ)
    (he : ∀ a, E a → ∀ z, early (put _ ⟨a,z⟩))
    (hc : ∀ c a, (∃ j, ¬ balanced (B a j) (c j) D) → ∀ z, current c (put c ⟨a,z⟩))
    (hl : (∑ w, if early w then (1:ℝ) else 0) ≤ L)
    (hu : ∀ c, (∑ w, if current c w then (1:ℝ) else 0) ≤ R) :
    bill B E θ ≤ (1+θ) * (L + 2^(Fintype.card I) * R) := by
  unfold bill
  refine (sum_le_sum (s := univ) (fun a _ => charge (B a) (E a) hγ hγ' hθ hθ' hD hr (hs a))).trans ?_
  rw [← mul_sum, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ((transfer B _ (put _) E early he).trans hl) ?_
  rw [sum_comm]
  have hcst : (∑ _c : I → Bool, R) = 2^(Fintype.card I) * R := by
    simp [sum_const,nsmul_eq_mul]
  rw [← hcst]
  refine sum_le_sum fun c _ => ?_
  exact (transfer B c (put c) (fun a => ∃ j, ¬ balanced (B a j) (c j) D)
    (current c) (hc c)).trans (hu c)

#print axioms choices_card
#print axioms transfer
#print axioms cell
end Dasef.Corner
