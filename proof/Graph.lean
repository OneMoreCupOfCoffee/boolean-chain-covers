import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Centered moments and graphs with no isolated vertices

Finite algebra in Appendix C, §4. Vertices are labels, even if two assignments
take the same value. Edges are unordered two-element subsets. All edge weights
in a product can depend on the same draw.
-/

namespace Dasef.Graph

open Finset

variable {ι σ R A : Type*} [DecidableEq ι] [CommRing R] [CommRing A]

/-- Simple graphs on the labeled vertex set `V` in which every vertex occurs. -/
def covering (V : Finset ι) : Finset (Finset (Finset ι)) :=
  (V.powersetCard 2).powerset.filter fun G => G.biUnion id = V

/-- Every surviving graph has at least half as many edges as vertices. -/
theorem edge_bound {V : Finset ι} {G : Finset (Finset ι)} (h : G ∈ covering V) :
    V.card ≤ 2 * G.card := by
  obtain ⟨hG, hV⟩ := mem_filter.mp h
  calc
    V.card = (G.biUnion id).card := congrArg card hV.symm
    _ ≤ ∑ e ∈ G, (id e).card := card_biUnion_le
    _ = ∑ _e ∈ G, 2 := sum_congr rfl fun _e he =>
      (mem_powersetCard.mp (mem_powerset.mp hG he)).2
    _ = 2 * G.card := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- A graph on `V` occurs in the expansion on `T` exactly when `T` contains
every endpoint. -/
private theorem induced {T V : Finset ι} (h : T ⊆ V) :
    (T.powersetCard 2).powerset =
      (V.powersetCard 2).powerset.filter fun G => G.biUnion id ⊆ T := by
  ext G
  simp only [mem_filter, mem_powerset, biUnion_subset, id_eq]
  constructor
  · intro hG
    exact ⟨hG.trans (powersetCard_mono h), fun _e he => (mem_powersetCard.mp (hG he)).1⟩
  · rintro ⟨hG, hT⟩ e he
    exact mem_powersetCard.mpr ⟨hT e he, (mem_powersetCard.mp (hG he)).2⟩

/-- The inclusion-exclusion coefficient for a graph with endpoint set `U`.
If a vertex is isolated, pairing subsets that differ there cancels the sum. -/
theorem coefficient {U V : Finset ι} (h : U ⊆ V) :
    (∑ T ∈ V.powerset, if U ⊆ T then (-1 : R) ^ (V.card - T.card) else 0) =
      if U = V then 1 else 0 := by
  by_cases he : U = V
  · subst U
    rw [ite_eq_left rfl, sum_eq_single V]
    · simp
    · intro T hT hne
      exact ite_eq_right fun hs => hne (Subset.antisymm (mem_powerset.mp hT) hs)
    · simp
  rw [ite_eq_right he]
  obtain ⟨v, hv, hu⟩ := not_subset.mp (show ¬ V ⊆ U from
    fun hvu => he (Subset.antisymm h hvu))
  rw [← insert_erase hv, sum_powerset_insert (notMem_erase v V), ← sum_add_distrib]
  refine sum_eq_zero fun T hT => ?_
  have hvT := notMem_mono (mem_powerset.mp hT) (notMem_erase v V)
  have hc := card_le_card (mem_powerset.mp hT)
  rw [card_insert_of_notMem hvT, card_insert_of_notMem (notMem_erase v V),
    Nat.add_sub_add_right, Nat.succ_sub hc, pow_succ]
  by_cases hUT : U ⊆ T <;> simp [subset_insert_iff_of_notMem hu, hUT]

/-- Expand each pair factor as `(w e - 1) + 1`, then group by the chosen edges. -/
theorem expansion (V : Finset ι) (w : Finset ι → R) :
    (∑ T ∈ V.powerset, (-1 : R) ^ (V.card - T.card) * ∏ e ∈ T.powersetCard 2, w e) =
      ∑ G ∈ covering V, ∏ e ∈ G, (w e - 1) := by
  let P (G : Finset (Finset ι)) := ∏ e ∈ G, (w e - 1)
  calc
    _ = ∑ T ∈ V.powerset, ∑ G ∈ (V.powersetCard 2).powerset,
          (if G.biUnion id ⊆ T then (-1 : R) ^ (V.card - T.card) else 0) * P G := by
      refine sum_congr rfl fun T hT => ?_
      have hprod : (∏ e ∈ T.powersetCard 2, w e) =
          ∑ G ∈ (T.powersetCard 2).powerset, P G := by
        simpa only [P, sub_add_cancel] using
          prod_add_one (f := fun e => w e - 1) (T.powersetCard 2)
      rw [hprod, induced (mem_powerset.mp hT), sum_filter, mul_sum]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero]
    _ = _ := by
      rw [sum_comm, covering, sum_filter]
      refine sum_congr rfl fun G hG => ?_
      have h : G.biUnion id ⊆ V :=
        biUnion_subset.mpr fun _e he => (mem_powersetCard.mp (mem_powerset.mp hG he)).1
      rw [← sum_mul, coefficient h, ite_mul, one_mul, zero_mul]

/-- The same expansion averaged over an arbitrary finite mixture. -/
theorem mixture (V : Finset ι) (Ω : Finset σ) (p : σ → R) (w : σ → Finset ι → R) :
    (∑ T ∈ V.powerset, (-1 : R) ^ (V.card - T.card) *
      ∑ a ∈ Ω, p a * ∏ e ∈ T.powersetCard 2, w a e) =
      ∑ G ∈ covering V, ∑ a ∈ Ω, p a * ∏ e ∈ G, (w a e - 1) := by
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := covering V)]
  refine sum_congr rfl fun a _ha => ?_
  simp_rw [mul_left_comm _ (p a), ← mul_sum, expansion]

omit [DecidableEq ι] in
/-- Pointwise centering identity, including order zero. -/
theorem centered_pow (V : Finset ι) (Y : R) :
    (Y - 1) ^ V.card = ∑ T ∈ V.powerset, (-1 : R) ^ (V.card - T.card) * Y ^ T.card := by
  rw [sub_eq_add_neg, ← sum_pow_mul_eq_add_pow]
  exact sum_congr rfl fun _T _hT => mul_comm _ _

private theorem map_signed (E : A →+ R) (n : ℕ) (x : A) :
    E ((-1) ^ n * x) = (-1) ^ n * E x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Center a moment whose raw subset moments have the pair-product form.
Only additivity of expectation is used. The Gaussian product identity is an
input to this algebraic theorem. -/
theorem centered_moment (V : Finset ι) (E : A →+ R) (Y : A)
    (Ω : Finset σ) (p : σ → R) (w : σ → Finset ι → R)
    (raw : ∀ T ⊆ V, E (Y ^ T.card) = ∑ a ∈ Ω, p a * ∏ e ∈ T.powersetCard 2, w a e) :
    E ((Y - 1) ^ V.card) = ∑ G ∈ covering V, ∑ a ∈ Ω, p a * ∏ e ∈ G, (w a e - 1) := by
  rw [centered_pow V, map_sum, ← mixture]
  refine sum_congr rfl fun T hT => ?_
  rw [map_signed, raw T (mem_powerset.mp hT)]

variable [Fintype ι] [Fintype σ]

private theorem pair_test {i j : ι} (hij : i ≠ j)
    (p : σ → R) (hp : ∑ x, p x = 1) (g h : σ → R) :
    (∑ a : ι → σ, (∏ k, p (a k)) * (g (a i) * h (a j))) =
      (∑ x, p x * g x) * ∑ y, p y * h y := by
  let F (k : ι) (x : σ) := p x * ((if k = i then g x else 1) * (if k = j then h x else 1))
  calc
    _ = ∑ a : ι → σ, ∏ k, F k (a k) := by
      simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ k, ∑ x, F k x := (Fintype.prod_sum F).symm
    _ = ∏ k : ι, ((if k = i then ∑ x, p x * g x else 1) *
                    (if k = j then ∑ x, p x * h x else 1)) := by
      refine prod_congr rfl fun k _ => ?_
      by_cases hi : k = i
      · subst k
        simp [F, hij]
      · by_cases hj : k = j <;> simp [F, hi, hj, hij.symm, hp]
    _ = _ := by simp only [prod_mul_distrib, Fintype.prod_ite_eq']

/-- Under the product law on replicas, any one edge has the two-draw law.
The endpoint labels must differ, but their assigned values may coincide. -/
theorem edge_marginal {i j : ι} (hij : i ≠ j) (p : σ → R)
    (hp : ∑ x, p x = 1) (f : σ → σ → R) :
    (∑ a : ι → σ, (∏ k, p (a k)) * f (a i) (a j)) =
      ∑ x, ∑ y, (p x * p y) * f x y := by
  classical
  calc
    _ = ∑ a : ι → σ, ∑ z : σ,
          (∏ k, p (a k)) * ((if a i = z then 1 else 0) * f z (a j)) := by
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [pair_test hij p hp (fun x => if x = z then 1 else 0) (f z)]
      simp [mul_sum, mul_assoc]

#print axioms edge_bound
#print axioms coefficient
#print axioms expansion
#print axioms mixture
#print axioms centered_pow
#print axioms centered_moment
#print axioms edge_marginal

end Dasef.Graph
