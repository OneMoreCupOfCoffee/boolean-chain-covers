import Layers
import Geometry
import Transport

/-!
# Log-factorial potential and exact table probabilities

The fixed part of the negative log mass is the log-factorial of the number
of sites minus the sum of row log-factorials. Cells enter positively and
column margins negatively. The normalizer changes when the margins change.
-/

noncomputable section
namespace Dasef.TableMass

open Finset Real Curvature Layers

variable {B Q I : Type} [Fintype B] [Fintype Q] [Fintype I]

def offset (size : B → ℕ) : ℝ :=
  logFac (∑ b, size b : ℕ) - ∑ b, logFac (size b)

/-- Recover the log multinomial from the exact natural-number identity. -/
theorem log_multinomial (m : Q → ℕ) :
    log (Nat.multinomial univ m : ℝ) =
      logFac (∑ q, m q : ℕ) - ∑ q, logFac (m q) := by
  have hs := congrArg (fun n : ℕ => log (n : ℝ)) (Nat.multinomial_spec univ m)
  simp only [Nat.cast_mul, Nat.cast_prod] at hs
  have hm : (Nat.multinomial univ m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hf (q : Q) : ((m q).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [Real.log_mul (prod_ne_zero_iff.mpr (fun q _ => hf q)) hm,
    Real.log_prod (fun q _ => hf q)] at hs
  simp only [logFac, Int.toNat_natCast]
  linarith

theorem weight_pos (m : Q → ℕ) (T : B → Q → ℕ) : 0 < weight m T := by
  have hm (f : Q → ℕ) : 0 < (Nat.multinomial univ f : ℝ) := by
    exact_mod_cast Nat.multinomial_pos univ f
  exact div_pos (prod_pos fun b _ => hm (T b)) (hm m)

theorem total {size : B → ℕ} {m : Q → ℕ} {T : B → Q → ℕ}
    (hT : Feasible size m T) : ∑ q, m q = ∑ b, size b := by
  calc
    _ = ∑ q, ∑ b, T b q := sum_congr rfl fun q _ => (hT.2 q).symm
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun b _ => hT.1 b

/-- All rows arbitrary, including empty rows. -/
theorem log_weight (size : B → ℕ) (m : Q → ℕ) (T : B → Q → ℕ)
    (hT : Feasible size m T) :
    log (weight m T) =
      -(offset size + (∑ b, ∑ q, logFac (T b q)) - ∑ q, logFac (m q)) := by
  have hm (f : Q → ℕ) : (Nat.multinomial univ f : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  rw [weight, Real.log_div (prod_ne_zero_iff.mpr (fun b _ => hm (T b))) (hm m),
    Real.log_prod (fun b _ => hm (T b))]
  simp only [log_multinomial, hT.1, total hT, sum_sub_distrib, offset]
  ring

/-- Use the ordinary cells and margins, leaving the extra coordinate type empty. -/
def plain (m : Q → ℕ) (T : B → Q → ℕ) : Geometry.Index B Q Empty → ℤ :=
  Sum.elim (fun bq => T bq.1 bq.2) (Sum.elim Empty.elim (fun q => m q))

theorem exp_plain (size : B → ℕ) (m : Q → ℕ) (T : B → Q → ℕ)
    (hT : Feasible size m T) :
    exp (-potential (offset size) Geometry.sign (plain m T)) = weight m T := by
  rw [← Real.exp_log (weight_pos m T), log_weight size m T hT]
  apply congrArg Real.exp
  rw [potential, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Geometry.sign, plain, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
    sum_neg_distrib, Fintype.sum_empty]
  ring

/-- Rows indexed by `some i` are movable. The `none` row holds all special sites.
Its cell entries contribute to the margins just like those of other rows. -/
def counts (m : Q → ℕ) (T : Option I → Q → ℕ) : Geometry.Index I Q Q → ℤ :=
  Sum.elim (fun iq => T (some iq.1) iq.2)
    (Sum.elim (fun q => T none q) (fun q => m q))

theorem exp_mass (size : Option I → ℕ) (m : Q → ℕ) (T : Option I → Q → ℕ)
    (hT : Feasible size m T) :
    exp (-potential (offset size) Geometry.sign (counts m T)) = weight m T := by
  rw [← Real.exp_log (weight_pos m T), log_weight size m T hT]
  apply congrArg Real.exp
  rw [potential, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Geometry.sign, counts, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
    sum_neg_distrib, Fintype.sum_option]
  ring

/-- Exact probability under a uniform word with the specified margins. -/
theorem probability [DecidableEq I] [DecidableEq Q]
    (size : Option I → ℕ) (m : Q → ℕ) (T : Option I → Q → ℕ)
    (hT : Feasible size m T) :
    exp (-potential (offset size) Geometry.sign (counts m T)) = Layers.probability size m T := by
  rw [exp_mass size m T hT, table_probability size m T (total hT) hT]

theorem normalized [DecidableEq I] [DecidableEq Q]
    (size : Option I → ℕ) (m : Q → ℕ) (hm : ∑ q, m q = ∑ b, size b) :
    (∑ T ∈ tables size m, exp (-potential (offset size) Geometry.sign (counts m T))) = 1 := by
  rw [← Layers.normalized size m hm]
  exact sum_congr rfl fun T hT => exp_mass size m T ((mem_tables _ _ _).mp hT)

/-- A shift of ordinary cells changes all letter margins by the corresponding
column sums and leaves the special row fixed. -/
theorem counts_add {size : Option I → ℕ} {m m' : Q → ℕ} {T T' : Option I → Q → ℕ}
    (hT : Feasible size m T) (hT' : Feasible size m' T') (a : I × Q → ℤ)
    (ha : ∀ i q, (T (some i) q : ℤ) + a (i,q) = T' (some i) q)
    (h0 : T none = T' none) :
    counts m T + Geometry.move Q a = counts m' T' := by
  funext z
  rcases z with ⟨i,q⟩ | q | q
  · exact ha i q
  · simp [counts, Geometry.move, h0]
  · change (m q : ℤ) + (∑ i, a (i,q)) = (m' q : ℤ)
    rw [← hT.2 q, ← hT'.2 q, Fintype.sum_option, Fintype.sum_option, h0]
    simp only [Nat.cast_add, Nat.cast_sum, add_assoc, ← sum_add_distrib, ha]

/-- The transported ratio is new mass over old mass. In row factors the
layer-size multiplier therefore runs in the opposite direction. -/
theorem ratio {size : Option I → ℕ} {m m' : Q → ℕ} {T T' : Option I → Q → ℕ}
    (hT : Feasible size m T) (hT' : Feasible size m' T') (a : I × Q → ℤ)
    (ha : ∀ i q, (T (some i) q : ℤ) + a (i,q) = T' (some i) q)
    (h0 : T none = T' none) :
    Transport.ratio (potential (offset size) Geometry.sign) (counts m T) (Geometry.move Q a) =
      ((∏ b, (Nat.multinomial univ (T' b) : ℝ)) / ∏ b, (Nat.multinomial univ (T b) : ℝ)) *
        ((Nat.multinomial univ m : ℝ) / Nat.multinomial univ m') := by
  rw [Transport.ratio, Transport.change, counts_add hT hT' a ha h0,
    neg_sub, ← neg_sub_neg, Real.exp_sub, exp_mass size m' T' hT', exp_mass size m T hT]
  simp only [weight, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

#print axioms log_multinomial
#print axioms weight_pos
#print axioms total
#print axioms log_weight
#print axioms exp_plain
#print axioms exp_mass
#print axioms probability
#print axioms normalized
#print axioms counts_add
#print axioms ratio

end Dasef.TableMass
