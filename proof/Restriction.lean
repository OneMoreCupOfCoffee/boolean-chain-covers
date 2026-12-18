import Pinned
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field

/-! # Restricting a uniform injection to a mixed slot's earlier members -/

noncomputable section
namespace Dasef.Restriction
open Finset

variable {A B X Y : Type}

def left (a : Y ⊕ X ↪ B) : Y ↪ B := Function.Embedding.inl.trans a

def mean {S : Type} [Fintype S] (F : S → ℝ) := (∑ s, F s) / Fintype.card S

theorem mean_equiv {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T) (F : T → ℝ) :
    mean (fun a => F (e a)) = mean F := by
  rw [mean, mean, Fintype.card_congr e, e.sum_comp]

theorem mean_point {S : Type} [Fintype S] [DecidableEq S] (t : S) :
    mean (fun a => if a = t then 1 else 0) = 1 / (Fintype.card S : ℝ) := by simp [mean]

variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B]

open scoped Classical in
theorem fiber (p : Y ↪ B) (X : Type) [Fintype X] :
    univ.filter (fun a : Y ⊕ X ↪ B => left a = p) = Pinned.event p X := by
  ext a
  simp only [Pinned.event, mem_filter, mem_univ, true_and]
  exact ⟨fun h y => DFunLike.congr_fun h y, fun h => DFunLike.ext _ _ h⟩

/-- Each visible assignment has equally many completions, including the case
where no position is visible. -/
theorem left_uniform (F : (Y ↪ B) → ℝ)
    (h : Fintype.card Y + Fintype.card X ≤ Fintype.card B) :
    mean (fun a : Y ⊕ X ↪ B => F (left a)) = mean F := by
  classical
  unfold mean
  have hits : ∀ a ∈ (univ : Finset (Y ⊕ X ↪ B)), left a ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to' hits F, sum_div, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [fiber, sum_const, nsmul_eq_mul, ← div_mul_eq_mul_div, Pinned.probability p h,
    Fintype.card_embedding_eq, one_div, ← div_eq_inv_mul]

/-- Split off the visible sites of an arbitrary domain. -/
def split (e : Y ↪ A) : Y ⊕ Pinned.Free e ≃ A :=
  (Equiv.sumCongr e.toEquivRange (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))

/-- The earlier members can lie at any distinct positions of a slot. -/
theorem uniform (e : Y ↪ A) (h : Fintype.card A ≤ Fintype.card B) (F : (Y ↪ B) → ℝ) :
    mean (fun a : A ↪ B => F (e.trans a)) = mean F := by
  have hs : Fintype.card Y + Fintype.card (Pinned.Free e) ≤ Fintype.card B := by
    rw [← Fintype.card_sum, Fintype.card_congr (split e)]
    exact h
  refine Eq.trans ?_ (left_uniform F hs)
  exact mean_equiv (Equiv.embeddingCongr (split e).symm (Equiv.refl B)) (fun b => F (left b))

/-- A uniform permutation on the whole slot restricts to a uniform injection
on any visible subset. No positivity assumption on the size of Y. -/
theorem permutation_uniform (e : Y ↪ A) (F : (Y ↪ A) → ℝ) :
    mean (fun σ : Equiv.Perm A => F (e.trans σ.toEmbedding)) = mean F := by
  refine Eq.trans ?_ (uniform e le_rfl F)
  exact mean_equiv (Equiv.embeddingEquivOfFinite A).symm (fun b => F (e.trans b))

theorem position_uniform (x : A) (F : A → ℝ) :
    mean (fun σ : Equiv.Perm A => F (σ x)) = mean F := by
  let e : Unit ↪ A := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  refine Eq.trans ?_ (mean_equiv (Equiv.uniqueEmbeddingEquivResult (α := Unit) (β := A)) F)
  exact permutation_uniform e (fun b => F (b ()))

/-! ## Independent schedule components -/

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq A] in
theorem independent (F : I → A → ℝ) :
    mean (fun a : I → A => ∏ i, F i (a i)) = ∏ i, mean (F i) := by
  unfold mean
  rw [← Fintype.prod_sum F, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]

theorem synchronization (source target : I → A) :
    mean (fun σ : I → Equiv.Perm A => if ∀ i, σ i (source i) = target i then 1 else 0) =
      (1 / (Fintype.card A : ℝ)) ^ Fintype.card I := by
  let F := fun i => fun σ : Equiv.Perm A => if σ (source i) = target i then (1 : ℝ) else 0
  have hh (i) : mean (F i) = 1 / (Fintype.card A : ℝ) :=
    (position_uniform (source i) (fun x => if x = target i then 1 else 0)).trans (mean_point _)
  have prod (σ : I → Equiv.Perm A) :
      (if ∀ i, σ i (source i) = target i then (1 : ℝ) else 0) = ∏ i, F i (σ i) := by
    simp only [F, Fintype.prod_ite_zero, prod_const_one]
  simp only [prod, independent F, hh, prod_const, card_univ]

/-- One prescribed component per cut. In the application A is the product
of a subblock permutation and an orientation seed. -/
theorem components (target : I → A) :
    mean (fun a : I → A => if a = target then 1 else 0) =
      (1 / (Fintype.card A : ℝ)) ^ Fintype.card I := by
  rw [mean_point, Fintype.card_fun, Nat.cast_pow, div_pow, one_pow]

omit [DecidableEq A] in
/-- Equality of all point masses implies equality for arbitrary tests. -/
theorem of_atoms (f : A → B)
    (h : ∀ b, mean (fun a => if f a = b then 1 else 0) = 1 / (Fintype.card B : ℝ))
    (F : B → ℝ) : mean (fun a => F (f a)) = mean F := by
  have hits : ∀ a ∈ univ, f a ∈ univ := fun _ _ => mem_univ _
  rw [mean, mean, ← sum_fiberwise_of_maps_to' hits F, sum_div, sum_div]
  refine sum_congr rfl fun b _ => ?_
  have hb := h b
  rw [mean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hb
  rw [sum_const, nsmul_eq_mul, ← div_mul_eq_mul_div, hb, one_div, ← div_eq_inv_mul]

/-- Earlier members of the different slots can have different types and
different numbers of members. A test can depend jointly on all these choices. -/
theorem mixed_slots {V : I → Type} [∀ i, Fintype (V i)] (e : ∀ i, V i ↪ A)
    (F : ((i : I) → (V i ↪ A)) → ℝ) :
    mean (fun σ : I → Equiv.Perm A => F (fun i => (e i).trans (σ i).toEmbedding)) =
      mean F := by
  classical
  apply of_atoms (fun σ : I → Equiv.Perm A => fun i => (e i).trans (σ i).toEmbedding) _ F
  intro b
  let H := fun i => fun σ : Equiv.Perm A =>
    if (e i).trans σ.toEmbedding = b i then (1 : ℝ) else 0
  have hh (i) : mean (H i) = 1 / (Fintype.card (V i ↪ A) : ℝ) :=
    (permutation_uniform (e i) (fun x => if x = b i then 1 else 0)).trans (mean_point _)
  have hp (σ : I → Equiv.Perm A) :
      (if (fun i => (e i).trans (σ i).toEmbedding) = b then (1 : ℝ) else 0) =
        ∏ i, H i (σ i) := by
    simp only [H, funext_iff, Fintype.prod_ite_zero, prod_const_one]
  simp only [hp, independent H, hh]
  rw [Fintype.card_pi, Nat.cast_prod, prod_div_distrib, prod_const_one]

omit [DecidableEq A] [DecidableEq B] in
theorem pair (F : A → ℝ) (G : B → ℝ) :
    mean (fun z : A × B => F z.1 * G z.2) = mean F * mean G := by
  simp only [mean, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, Fintype.card_prod,
    Nat.cast_mul, div_mul_div_comm]

/-- One independent permutation per nonrepresentative cut, a full injection
of group IDs, and independent remaining components per cut. The observable
can depend on the entire injection, including the future and earlier slots. -/
theorem schedule {R K : Type} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    (source target : I → K) (p : Y ↪ B) (rest : R → A) (F : (Y ⊕ X ↪ B) → ℝ) :
    mean (fun z : (I → Equiv.Perm K) × (Y ⊕ X ↪ B) × (R → A) =>
      (if ∀ i, z.1 i (source i) = target i then (1 : ℝ) else 0) *
      ((if ∀ y, z.2.1 (.inl y) = p y then F z.2.1 else 0) *
        (if z.2.2 = rest then 1 else 0))) =
    (1 / (Fintype.card K : ℝ)) ^ Fintype.card I *
      ((1 / ((Fintype.card B).descFactorial (Fintype.card Y) : ℝ) *
        mean (fun b : X ↪ Pinned.Free p => F (Pinned.extend p b))) *
        (1 / (Fintype.card A : ℝ)) ^ Fintype.card R) := by
  let sync := fun σ : I → Equiv.Perm K =>
    if ∀ i, σ i (source i) = target i then (1 : ℝ) else 0
  let ids := fun a : Y ⊕ X ↪ B => if ∀ y, a (.inl y) = p y then F a else 0
  let other := fun a : R → A => if a = rest then (1 : ℝ) else 0
  have hs : mean sync = _ := synchronization source target
  have ho : mean other = _ := components rest
  have hg : mean ids = 1 / ((Fintype.card B).descFactorial (Fintype.card Y) : ℝ) *
      mean (fun b : X ↪ Pinned.Free p => F (Pinned.extend p b)) := by
    unfold mean ids
    rw [← sum_filter]
    exact Pinned.masked_average p F
  rw [pair sync (fun z : (Y ⊕ X ↪ B) × (R → A) => ids z.1 * other z.2), pair ids other, hs, hg, ho]

#print axioms of_atoms
#print axioms mixed_slots
#print axioms pair
#print axioms schedule
#print axioms mean_equiv
#print axioms mean_point
#print axioms fiber
#print axioms left_uniform
#print axioms uniform
#print axioms permutation_uniform
#print axioms position_uniform
#print axioms independent
#print axioms synchronization
#print axioms components

end Dasef.Restriction
