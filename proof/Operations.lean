import SupportedProducts

/-!
# Operations induced by actual injections

The per-move input specifies the two letters and the number transferred.
Each occupied block has a unique move by injectivity of place. Every other
block and the aggregate special row receive the empty operation.
-/

noncomputable section

namespace Dasef.Ratios

open Finset Projection Geometry

variable {G R S P Q : Type} {M : P → S → Type}
    [Fintype S] [∀ p i, Fintype (M p i)] [DecidableEq G] [DecidableEq R]

/-- The unique move placed at a main block, if any. -/
def operation (D : Type) (op : ∀ p, (Σ i, M p i) → Q × Q × ℕ)
    (x : Draw G R M) : Block G D R → Option (Q × Q × ℕ) :=
  Sum.elim (fun b =>
    if h : ∃ m, place x.2 m = b then some (op x.1 h.choose) else none) (fun _ => none)

/-- Reading the operation at an assigned block returns exactly its move. -/
theorem operation_at (D : Type) (op : ∀ p, (Σ i, M p i) → Q × Q × ℕ)
    (x : Draw G R M) (m : Σ i, M x.1 i) :
    operation D op x (.inl (place x.2 m)) = some (op x.1 m) := by
  have h : ∃ k, place x.2 k = place x.2 m := ⟨m, rfl⟩
  have he : h.choose = m := (place x.2).injective h.choose_spec
  rw [operation, Sum.elim_inl, dite_eq_left h, he]

variable [Fintype Q]

/-- A certificate in the exact form required by supported_event. -/
theorem describes_entries (D : Type) (w : ∀ p, (Σ i, M p i) → Q → ℤ)
    (op : ∀ p, (Σ i, M p i) → Q × Q × ℕ)
    (h : ∀ p m, Describes (w p m) (some (op p m)))
    (x : Draw G R M) (b : Block G D R) :
    Describes (fun j => entries D w x (b,j)) (operation D op x b) := by
  rcases b with b | b
  · change Describes (load (w x.1) x.2 b) (operation D op x (.inl b))
    by_cases hb : ∃ m, place x.2 m = b
    · obtain ⟨m, rfl⟩ := hb
      rw [operation_at, load, sum_eq_single m]
      · simpa using h x.1 m
      · intro k _ hk
        simp [(place x.2).injective.ne hk]
      · simp
    · have hmiss : ∀ m, place x.2 m ≠ b := fun m e => hb ⟨m,e⟩
      simp [operation, load, hmiss, Describes]
  · exact fun _ => rfl

/-- The same description on every row. The special row indexed by none
has zero increment, even when some individual main moves are infeasible. -/
theorem describes_rows (D : Type) [Fintype G] [Fintype D] [Fintype R]
    (w : ∀ p, (Σ i, M p i) → Q → ℤ)
    (op : ∀ p, (Σ i, M p i) → Q × Q × ℕ)
    (h : ∀ p m, Describes (w p m) (some (op p m)))
    (x : Draw G R M) (b : Option (Block G D R)) :
    Describes (fun j => move Q (entries D w x) (Support.cell b j))
      (b.bind (operation D op x)) := by
  cases b with
  | none => exact fun _ => rfl
  | some i => exact describes_entries D w op h x i

omit [Fintype Q] in
/-- Unoccupied and excluded blocks contribute 1. The product over all
ordinary blocks is exactly the product over the moves in this packing. -/
theorem product_moves (D : Type) [Fintype G] [Fintype D] [Fintype R]
    (op : ∀ p, (Σ i, M p i) → Q × Q × ℕ)
    (x : Draw G R M) (T : Block G D R → Q → ℕ) :
    (∏ b, factor (T b) (operation D op x b)) =
      ∏ m, factor (T (.inl (place x.2 m))) (some (op x.1 m)) := by
  rw [Fintype.prod_sum_type]
  have ht : ∏ b : D × R, factor (T (.inr b)) (operation D op x (.inr b)) = 1 :=
    prod_eq_one fun _ _ => rfl
  rw [ht, mul_one]
  let s := univ.map (place x.2)
  have hmiss (b : G × R) (hb : b ∉ s) :
      factor (T (.inl b)) (operation D op x (.inl b)) = 1 := by
    have h : ¬∃ m, place x.2 m = b := by simpa [s] using hb
    rw [operation, Sum.elim_inl, dite_eq_right h]
    rfl
  rw [← prod_subset (subset_univ s) (fun b _ hb => hmiss b hb)]
  unfold s
  rw [prod_map]
  exact prod_congr rfl fun m _ => by rw [operation_at]

#print axioms operation_at
#print axioms describes_entries
#print axioms describes_rows
#print axioms product_moves

end Dasef.Ratios
