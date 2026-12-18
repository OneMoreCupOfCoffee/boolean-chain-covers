import MarkerHash
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recombining conditional marker laws

The count state x may include the entire vector of regional symbol counts.
Its law can have arbitrary dependence. The product hypothesis applies only
inside one typical state, separately for each such x.
-/

noncomputable section
namespace Dasef.MarkerTuple
open Finset

/-- Put the additive exceptional error in MarkerHash.hash_bounds on the
same relative scale as the atom tolerance. -/
theorem scaled_atom {m δ ε f : ℝ} (hm : 0 < m)
    (h : (1 - δ) / m - ε ≤ f ∧ f ≤ (1 + δ) / m + ε) :
    1 - (δ + m * ε) ≤ m * f ∧ m * f ≤ 1 + (δ + m * ε) := by
  have hl := mul_le_mul_of_nonneg_left h.1 hm.le
  have hu := mul_le_mul_of_nonneg_left h.2 hm.le
  rw [mul_sub, mul_div_cancel₀ _ hm.ne'] at hl
  rw [mul_add, mul_div_cancel₀ _ hm.ne'] at hu
  constructor <;> linarith

private theorem scaled_product {I : Type*} [Fintype I] {m δ ε : ℝ} (hm : 0 < m)
    (hd : δ + m * ε ≤ 1) (f : I → ℝ)
    (h : ∀ i, (1 - δ) / m - ε ≤ f i ∧ f i ≤ (1 + δ) / m + ε) :
    (1 - (δ + m * ε)) ^ Fintype.card I ≤ m ^ Fintype.card I * ∏ i, f i ∧
    m ^ Fintype.card I * ∏ i, f i ≤ (1 + (δ + m * ε)) ^ Fintype.card I := by
  have hs (i) := scaled_atom hm (h i)
  have hlo : 0 ≤ 1 - (δ + m * ε) := sub_nonneg.mpr hd
  have hl : (∏ _i : I, (1 - (δ + m * ε))) ≤ ∏ i, m * f i :=
    prod_le_prod₀ (fun _ _ => hlo) (fun i _ => (hs i).1)
  have hu : (∏ i, m * f i) ≤ ∏ _i : I, (1 + (δ + m * ε)) :=
    prod_le_prod₀ (fun i _ => hlo.trans (hs i).1) (fun i _ => (hs i).2)
  simpa only [prod_mul_distrib, prod_const, card_univ] using And.intro hl hu

variable {X I A : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype A] [Nonempty A]

/-- A typical-state product law plus an arbitrary exceptional mass. The
inputs p and J are the count-state marginal and the joint masses of the
count state and prescribed tuple. Zero-mass states need no division. -/
theorem tuple_bounds (p : X → ℝ) (good : Finset X)
    (J : X → (I → A) → ℝ) (atom : X → I → A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hJ : ∀ x z, 0 ≤ J x z ∧ J x z ≤ p x)
    {η δ ε : ℝ} (hbad : ∑ x ∈ univ \ good, p x ≤ η)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hd : δ + Fintype.card A * ε ≤ 1)
    (hcond : ∀ x ∈ good, ∀ z, J x z = p x * ∏ i, atom x i (z i))
    (hatom : ∀ x ∈ good, ∀ i a,
      (1 - δ) / Fintype.card A - ε ≤ atom x i a ∧
      atom x i a ≤ (1 + δ) / Fintype.card A + ε)
    (z : I → A) :
    let m : ℝ := Fintype.card A
    let r := Fintype.card I
    let d := δ + m * ε
    (1 - η) * (1 - d) ^ r ≤ m ^ r * ∑ x, J x z ∧
      m ^ r * ∑ x, J x z ≤ (1 + d) ^ r + m ^ r * η := by
  intro m r d
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 ≤ d := add_nonneg hδ (mul_nonneg hm.le hε)
  have hlo : 0 ≤ 1 - d := sub_nonneg.mpr hd
  have hb : (∑ x ∈ univ \ good, p x) + (∑ x ∈ good, p x) = 1 :=
    (sum_sdiff (subset_univ good)).trans ht
  have hgood : 1 - η ≤ ∑ x ∈ good, p x := by linarith
  have hle : ∑ x ∈ good, p x ≤ 1 := by
    have hnn : 0 ≤ ∑ x ∈ univ \ good, p x := sum_nonneg fun x _ => hp x
    linarith
  have hlo' (x) (hx : x ∈ good) :
      p x * (1 - d) ^ r ≤ m ^ r * J x z ∧ m ^ r * J x z ≤ p x * (1 + d) ^ r := by
    have h := scaled_product hm hd (fun i => atom x i (z i)) (fun i => hatom x hx i (z i))
    rw [hcond x hx z, mul_left_comm (m ^ r)]
    exact ⟨mul_le_mul_of_nonneg_left h.1 (hp x), mul_le_mul_of_nonneg_left h.2 (hp x)⟩
  constructor
  · calc
      _ ≤ (∑ x ∈ good, p x) * (1 - d) ^ r :=
        mul_le_mul_of_nonneg_right hgood (pow_nonneg hlo _)
      _ ≤ m ^ r * ∑ x ∈ good, J x z := by
        rw [sum_mul, mul_sum]
        exact sum_le_sum fun x hx => (hlo' x hx).1
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ good) fun x _ _ => (hJ x z).1)
        (pow_nonneg hm.le _)
  · have hbad' : ∑ x ∈ univ \ good, J x z ≤ η :=
      (sum_le_sum fun x _ => (hJ x z).2).trans hbad
    have hupper : m ^ r * ∑ x ∈ good, J x z ≤ (1 + d) ^ r := by
      calc
        _ ≤ (∑ x ∈ good, p x) * (1 + d) ^ r := by
          rw [mul_sum, sum_mul]
          exact sum_le_sum fun x hx => (hlo' x hx).2
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hle
    rw [← sum_sdiff (subset_univ good), add_comm, mul_add]
    exact add_le_add hupper (mul_le_mul_of_nonneg_left hbad' (pow_nonneg hm.le _))

section Initial

variable {Ω : Type*} [DecidableEq A]

/-- The portion of a finite layer having a specified value of a statistic. -/
def slice {Y : Type*} [DecidableEq Y] (s : Finset Ω) (f : Ω → Y) (y : Y) :=
  s.filter fun ω => f ω = y

private theorem total_slices (s : Finset Ω) (state : Ω → X) :
    ∑ x, ((slice s state x).card : ℝ) = s.card := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (s := s) (t := univ) (f := state) (fun _ _ => mem_univ _)).symm

/-- Under the uniform law on a nonempty finite layer, bound the actual
number of words in each marker fiber. The factorization input is an identity
of counts inside typical states, so empty fibers cause no exceptional case. -/
theorem initial_bounds (s : Finset Ω) (hs : s.Nonempty)
    (state : Ω → X) (marker : Ω → I → A) (good : Finset X)
    (atom : X → I → A → ℝ)
    {η δ ε : ℝ} (hbad : ∑ x ∈ univ \ good, ((slice s state x).card : ℝ) ≤ η * s.card)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hd : δ + Fintype.card A * ε ≤ 1)
    (hcond : ∀ x ∈ good, ∀ z,
      ((slice (slice s marker z) state x).card : ℝ) =
        (slice s state x).card * ∏ i, atom x i (z i))
    (hatom : ∀ x ∈ good, ∀ i a,
      (1 - δ) / Fintype.card A - ε ≤ atom x i a ∧
      atom x i a ≤ (1 + δ) / Fintype.card A + ε)
    (z : I → A) :
    let m : ℝ := Fintype.card A
    let r := Fintype.card I
    let d := δ + m * ε
    (1 - η) * (1 - d) ^ r * s.card / m ^ r ≤ ((slice s marker z).card : ℝ) ∧
      ((slice s marker z).card : ℝ) ≤ ((1 + d) ^ r + m ^ r * η) * s.card / m ^ r := by
  intro m r d
  have hl : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hm : 0 < m := by unfold m; positivity
  let p (x) : ℝ := (slice s state x).card / (s.card : ℝ)
  let J (x) (y) : ℝ := (slice (slice s marker y) state x).card / (s.card : ℝ)
  have hp (x) : 0 ≤ p x := by unfold p; positivity
  have ht : ∑ x, p x = 1 := by
    unfold p
    rw [← sum_div, total_slices, div_self hl.ne']
  have hj (x y) : 0 ≤ J x y ∧ J x y ≤ p x := by
    refine ⟨by unfold J; positivity, div_le_div_of_nonneg_right ?_ hl.le⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro ω hω
    obtain ⟨hy, he⟩ := mem_filter.mp hω
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, he⟩
  have hb : ∑ x ∈ univ \ good, p x ≤ η := by
    unfold p
    rw [← sum_div, div_le_iff₀ hl]
    exact hbad
  have hc (x) (hx : x ∈ good) (y) : J x y = p x * ∏ i, atom x i (y i) := by
    unfold J p
    rw [hcond x hx y, div_mul_eq_mul_div]
  have h := tuple_bounds p good J atom hp ht hj hb hδ hε hd hc hatom z
  have eq : ∑ x, J x z = ((slice s marker z).card : ℝ) / s.card := by
    unfold J
    rw [← sum_div, total_slices]
  change (1 - η) * (1 - d) ^ r ≤ m ^ r * ∑ x, J x z ∧
      m ^ r * ∑ x, J x z ≤ (1 + d) ^ r + m ^ r * η at h
  rw [eq, ← mul_div_assoc, le_div_iff₀ hl, div_le_iff₀ hl] at h
  rw [div_le_iff₀ (pow_pos hm r), le_div_iff₀ (pow_pos hm r),
    mul_comm ((slice s marker z).card : ℝ)]
  exact h

end Initial

/-- A positive lower relative factor ensures that the designated initial
tuple exists. Its reciprocal count is the conditional mass per word. -/
theorem conditional_word {N : ℕ} {L M lo hi : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hlo : 0 < lo) (h : lo * L / M ≤ (N : ℝ) ∧ (N : ℝ) ≤ hi * L / M) :
    0 < N ∧ M / (hi * L) ≤ 1 / (N : ℝ) ∧ 1 / (N : ℝ) ≤ M / (lo * L) := by
  have hp : 0 < lo * L / M := by positivity
  have hn : (0 : ℝ) < N := hp.trans_le h.1
  refine ⟨by exact_mod_cast hn, ?_, ?_⟩
  · simpa only [one_div, inv_div] using one_div_le_one_div_of_le hn h.2
  · simpa only [one_div, inv_div] using one_div_le_one_div_of_le hp h.1

#print axioms scaled_atom
#print axioms tuple_bounds
#print axioms initial_bounds
#print axioms conditional_word

end Dasef.MarkerTuple
