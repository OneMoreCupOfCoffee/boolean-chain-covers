import TableMass

/-!
# Support of table laws and translation between margins

Ordinary cells, special-site cells and the full margin vector are integer
coordinates of a single state. Nonnegativity determines whether a translation
respecting the linear constraints stays in the target support.
-/

noncomputable section
namespace Dasef.Support

open Finset Real Curvature Layers TableMass

variable {I Q : Type}

abbrev State (I Q : Type) := Geometry.Index I Q Q → ℤ

def cell : Option I → Q → Geometry.Index I Q Q
  | some i, q => .inl (i, q)
  | none, q => .inr (.inl q)

def margin (q : Q) : Geometry.Index I Q Q := .inr (.inr q)

theorem counts_cell (m : Q → ℕ) (T : Option I → Q → ℕ) (b : Option I) (q : Q) :
    counts m T (cell b q) = (T b q : ℤ) := by
  cases b <;> rfl

theorem counts_injective (m : Q → ℕ) : Function.Injective (counts (I := I) m) := by
  intro T T' h
  funext b q
  have he := congrFun h (cell b q)
  rw [counts_cell, counts_cell] at he
  exact_mod_cast he

variable [Fintype I] [Fintype Q]

/-- A translation has zero row sums. Its encoded margin displacement is
the column sum of its cell displacements and takes `m` to `m'`. -/
def Shift (m m' : Q → ℕ) (d : State I Q) : Prop :=
  (∀ b, (∑ q, d (cell b q)) = 0) ∧
  (∀ q, (∑ b, d (cell b q)) = d (margin q)) ∧
  (∀ q, (m q : ℤ) + d (margin q) = m' q)

variable {size : Option I → ℕ} {m m' : Q → ℕ} {x y d : State I Q}

theorem reverse (hd : Shift m m' d) : Shift m' m (-d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    simp only [Pi.neg_apply, sum_neg_distrib, hd.1 b, neg_zero]
  · intro q
    simp only [Pi.neg_apply, sum_neg_distrib, hd.2.1 q]
  · intro q
    rw [Pi.neg_apply, ← hd.2.2 q, add_neg_cancel_right]

theorem shift_move (a : I × Q → ℤ) (hr : ∀ i, ∑ q, a (i,q) = 0)
    (hc : ∀ q, (m q : ℤ) + ∑ i, a (i,q) = m' q) :
    Shift m m' (Geometry.move Q a) := by
  refine ⟨?_, ?_, hc⟩
  · rintro (_ | i)
    · simp [cell, Geometry.move]
    · exact hr i
  · intro q
    rw [Fintype.sum_option]
    simp [cell, Geometry.move, margin]

variable [DecidableEq I] [DecidableEq Q]

def states (size : Option I → ℕ) (m : Q → ℕ) : Finset (State I Q) :=
  (tables size m).image (counts m)

/-- There are no further support conditions beyond nonnegative entries,
the row sums, the column identities and the prescribed margins. -/
theorem mem_states (size : Option I → ℕ) (m : Q → ℕ) (x : State I Q) :
    x ∈ states size m ↔
      (∀ j, 0 ≤ x j) ∧
      (∀ b, (∑ q, x (cell b q)) = (size b : ℤ)) ∧
      (∀ q, (∑ b, x (cell b q)) = x (margin q)) ∧
      (∀ q, x (margin q) = m q) := by
  rw [states, mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hf := (mem_tables size m T).mp hT
    refine ⟨?_, ?_, ?_, fun _ => rfl⟩
    · rintro (⟨i,q⟩ | q | q) <;> simp [counts]
    · intro b
      simp only [counts_cell, ← Nat.cast_sum, hf.1 b]
    · intro q
      simp only [counts_cell, ← Nat.cast_sum, hf.2 q]
      rfl
  · rintro ⟨hn, hr, hc, hm⟩
    let T (b : Option I) (q : Q) := (x (cell b q)).toNat
    have he (b : Option I) (q : Q) : (T b q : ℤ) = x (cell b q) :=
      Int.toNat_of_nonneg (hn _)
    refine ⟨T, (mem_tables size m T).mpr ⟨?_, ?_⟩, ?_⟩
    · intro b
      have h : ((∑ q, T b q : ℕ) : ℤ) = size b := by
        simp only [Nat.cast_sum, he, hr b]
      exact_mod_cast h
    · intro q
      have h : ((∑ b, T b q : ℕ) : ℤ) = m q := by
        simp only [Nat.cast_sum, he, hc q, hm q]
      exact_mod_cast h
    · funext j
      rcases j with ⟨i,q⟩ | q | q
      · exact he (some i) q
      · exact he none q
      · exact (hm q).symm

theorem shift (hd : Shift m m' d) (hx : x ∈ states size m)
    (hn : ∀ j, 0 ≤ (x + d) j) : x + d ∈ states size m' := by
  obtain ⟨_, hr, hc, hm⟩ := (mem_states _ _ _).mp hx
  refine (mem_states _ _ _).mpr ⟨hn, ?_, ?_, ?_⟩
  · intro b
    simp only [Pi.add_apply, sum_add_distrib, hr b, hd.1 b, add_zero]
  · intro q
    simp only [Pi.add_apply, sum_add_distrib, hc q, hd.2.1 q]
  · intro q
    rw [Pi.add_apply, hm q, hd.2.2 q]

theorem unshift (hd : Shift m m' d) (hy : y ∈ states size m')
    (hn : ∀ j, 0 ≤ (y - d) j) : y - d ∈ states size m := by
  rw [sub_eq_add_neg] at hn ⊢
  exact shift (reverse hd) hy hn

theorem normalized (size : Option I → ℕ) (m : Q → ℕ)
    (hm : ∑ q, m q = ∑ b, size b) :
    (∑ x ∈ states size m, exp (-potential (offset size) Geometry.sign x)) = 1 := by
  rw [states, sum_image (counts_injective m).injOn]
  exact TableMass.normalized size m hm

theorem expectation (size : Option I → ℕ) (m : Q → ℕ) (F : State I Q → ℝ) :
    (∑ x ∈ states size m, exp (-potential (offset size) Geometry.sign x) * F x) =
      ∑ T ∈ tables size m, weight m T * F (counts m T) := by
  rw [states, sum_image (counts_injective m).injOn]
  refine sum_congr rfl fun T hT => ?_
  rw [exp_mass size m T ((mem_tables _ _ _).mp hT)]

#print axioms counts_cell
#print axioms counts_injective
#print axioms reverse
#print axioms shift_move
#print axioms mem_states
#print axioms shift
#print axioms unshift
#print axioms normalized
#print axioms expectation

end Dasef.Support
