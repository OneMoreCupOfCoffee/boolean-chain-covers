import Supported
import Support
import Ratios

/-!
# The supported table likelihood equals the earlier-move product

A proposed integer move may request more copies of its source letter than
are present. In that case both the supported ratio and the product vanish.
The margin after the move is fixed before observing the table.
-/

noncomputable section

namespace Dasef.Ratios

open Finset TableMass Support Layers

variable {I Q : Type}

/-- A signed row increment, before testing the availability of the letters. -/
def Describes (d : Q → ℤ) : Option (Q × Q × ℕ) → Prop
  | none => ∀ k, d k = 0
  | some (i, j, w) =>
    i ≠ j ∧ d i = -(w : ℤ) ∧ d j = w ∧ ∀ k, k ≠ i → k ≠ j → d k = 0

private theorem fits_of_valid (x y : Q → ℕ) (d : Q → ℤ)
    (op : Option (Q × Q × ℕ)) (ho : Describes d op)
    (hv : ∀ j, (x j : ℤ) + d j = y j) : Fits x y op := by
  rcases op with _ | ⟨i, j, w⟩
  · change y = x
    funext k
    have hd : d k = 0 := ho k
    have := hv k
    omega
  · obtain ⟨hij, hi, hj, hk⟩ := ho
    have hvi := hv i
    have hvj := hv j
    refine ⟨hij, by omega, by omega, by omega, ?_⟩
    intro k hki hkj
    have := hv k
    have := hk k hki hkj
    omega

/-- A negative shifted count forces the binomial factor to vanish. -/
theorem factor_zero (x : Q → ℕ) (d : Q → ℤ) (op : Option (Q × Q × ℕ))
    (ho : Describes d op) (k : Q) (hn : (x k : ℤ) + d k < 0) : factor x op = 0 := by
  rcases op with _ | ⟨i, j, w⟩
  · have hd : d k = 0 := ho k
    omega
  · obtain ⟨_, hi, hj, hk⟩ := ho
    by_cases hki : k = i
    · subst k
      rw [factor, ite_eq_right (by omega)]
    by_cases hkj : k = j
    · subst k
      omega
    have := hk k hki hkj
    omega

variable [Fintype I] [Fintype Q]

private theorem zero_product (m m' : Q → ℕ) (T : Option I → Q → ℕ)
    (a : I × Q → ℤ) (op : I → Option (Q × Q × ℕ))
    (hs : Shift m m' (Geometry.move Q a)) (hop : ∀ i, Describes (fun j => a (i,j)) (op i))
    (hn : ∃ j, (counts m T + Geometry.move Q a) j < 0) :
    (∏ i, factor (T (some i)) (op i)) = 0 := by
  obtain ⟨j, hj⟩ := hn
  rcases j with ⟨i,q⟩ | q | q
  · exact prod_eq_zero (mem_univ i) (factor_zero _ _ _ (hop i) q hj)
  · change (T none q : ℤ) + 0 < 0 at hj
    omega
  · change (m q : ℤ) + Geometry.move Q a (margin q) < 0 at hj
    rw [hs.2.2 q] at hj
    omega

variable [DecidableEq I] [DecidableEq Q]

/-- The formula is valid on the entire original layer, including all
infeasible proposed reverse moves. The special row never changes. -/
theorem supported_product (size : Option I → ℕ) (m m' : Q → ℕ) (T : Option I → Q → ℕ)
    (a : I × Q → ℤ) (op : I → Option (Q × Q × ℕ))
    (hT : Feasible size m T) (hs : Shift m m' (Geometry.move Q a))
    (hop : ∀ i, Describes (fun j => a (i,j)) (op i)) :
    Supported.ratio (Curvature.potential (offset size) Geometry.sign) (counts m T)
      (Geometry.move Q a) =
    (Nat.multinomial univ m : ℝ) / Nat.multinomial univ m' *
      ∏ i, factor (T (some i)) (op i) := by
  by_cases hn : ∀ j, 0 ≤ (counts m T + Geometry.move Q a) j
  · have hx : counts m T ∈ states size m :=
      mem_image_of_mem _ ((mem_tables _ _ _).mpr hT)
    obtain ⟨T', ht', he⟩ := mem_image.mp (Support.shift hs hx hn)
    have hT' := (mem_tables _ _ _).mp ht'
    have ha (i j) : (T (some i) j : ℤ) + a (i,j) = T' (some i) j :=
      (congrFun he (.inl (i,j))).symm
    have h0 : T none = T' none := by
      funext q
      have h : (T' none q : ℤ) = (T none q : ℤ) + 0 := congrFun he (.inr (.inl q))
      omega
    have hne : (Nat.multinomial univ (T none) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
    rw [Supported.valid _ _ _ hn, TableMass.ratio hT hT' a ha h0, ← prod_div_distrib,
      Fintype.prod_option, ← h0, div_self hne, one_mul, mul_comm]
    congr 1
    exact prod_congr rfl fun i _ => row_ratio _ _ _ (fits_of_valid _ _ _ _ (hop i) (ha i))
  · have h : ∃ j, (counts m T + Geometry.move Q a) j < 0 := by
      obtain ⟨j, hj⟩ := not_forall.mp hn
      exact ⟨j, lt_of_not_ge hj⟩
    rw [Supported.impossible _ _ _ h, zero_product m m' T a op hs hop h, mul_zero]

variable {S : Type} [Fintype S]

/-- Averaging respects the exact normalizer when all draws have the same
post-move letter margins. No conditioning on the move being feasible. -/
theorem supported_average (p : S → ℝ) (size : Option I → ℕ) (m m' : Q → ℕ)
    (T : Option I → Q → ℕ) (a : S → I × Q → ℤ)
    (op : S → I → Option (Q × Q × ℕ))
    (hT : Feasible size m T) (hs : ∀ s, Shift m m' (Geometry.move Q (a s)))
    (hop : ∀ s i, Describes (fun j => a s (i,j)) (op s i)) :
    (∑ s, p s * Supported.ratio (Curvature.potential (offset size) Geometry.sign)
      (counts m T) (Geometry.move Q (a s))) =
    (Nat.multinomial univ m : ℝ) / Nat.multinomial univ m' *
      ∑ s, p s * ∏ i, factor (T (some i)) (op s i) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [supported_product size m m' T (a s) (op s) hT (hs s) (hop s), mul_left_comm]

/-- The closed threshold event is the actual raw-product event on every
feasible input table, including the cases with zero factors. -/
theorem supported_threshold (p : S → ℝ) (size : Option I → ℕ) (m m' : Q → ℕ)
    (T : Option I → Q → ℕ) (a : S → I × Q → ℤ)
    (op : S → I → Option (Q × Q × ℕ))
    (hT : Feasible size m T) (hs : ∀ s, Shift m m' (Geometry.move Q (a s)))
    (hop : ∀ s i, Describes (fun j => a s (i,j)) (op s i)) (c : ℝ) :
    (∑ s, p s * Supported.ratio (Curvature.potential (offset size) Geometry.sign)
      (counts m T) (Geometry.move Q (a s))) ≤ c ↔
    (∑ s, p s * ∏ i, factor (T (some i)) (op s i)) ≤
      c * Nat.multinomial univ m' / Nat.multinomial univ m := by
  have hm : (0 : ℝ) < Nat.multinomial univ m := by exact_mod_cast Nat.multinomial_pos _ _
  have hm' : (0 : ℝ) < Nat.multinomial univ m' := by exact_mod_cast Nat.multinomial_pos _ _
  rw [supported_average p size m m' T a op hT hs hop, div_mul_eq_mul_div,
    div_le_iff₀ hm', le_div_iff₀ hm, mul_comm (Nat.multinomial univ m : ℝ)]

/-- Exact conversion of the lower-tail mass on states to a lower-tail
mass of the binomial statistic under the original table law. -/
theorem supported_event (p : S → ℝ) (size : Option I → ℕ) (m m' : Q → ℕ)
    (a : S → I × Q → ℤ) (op : S → I → Option (Q × Q × ℕ))
    (hs : ∀ s, Shift m m' (Geometry.move Q (a s)))
    (hop : ∀ s i, Describes (fun j => a s (i,j)) (op s i)) (c : ℝ) :
    (∑ x ∈ states size m,
      if (∑ s, p s * Supported.ratio (Curvature.potential (offset size) Geometry.sign)
        x (Geometry.move Q (a s))) ≤ c
      then Real.exp (-Curvature.potential (offset size) Geometry.sign x) else 0) =
    ∑ T ∈ tables size m,
      if (∑ s, p s * ∏ i, factor (T (some i)) (op s i)) ≤
        c * Nat.multinomial univ m' / Nat.multinomial univ m
      then weight m T else 0 := by
  rw [states, sum_image (counts_injective m).injOn]
  refine sum_congr rfl fun T hT => ?_
  have hf := (mem_tables _ _ _).mp hT
  simp only [supported_threshold p size m m' T a op hf hs hop c, exp_mass size m T hf]

#print axioms factor_zero
#print axioms supported_product
#print axioms supported_average
#print axioms supported_threshold
#print axioms supported_event

end Dasef.Ratios
