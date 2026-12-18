import Projection
import Reveal

/-!
# From conditional injection laws to a finite reveal tree

Condition on a fixed first array and a fixed packing of the second moves.
At each step a child law is uniform on the completions of one more slot.
-/

noncomputable section

namespace Dasef.Projection

open Finset Dasef.Reveal

section Uniform

variable {α : Type} [DecidableEq α]

/-- Uniform mass on a finite subset, extended by zero. -/
def mass (s : Finset α) (x : α) : ℝ := if x ∈ s then (s.card : ℝ)⁻¹ else 0

private theorem mass_total (s : Finset α) (hs : s.Nonempty) :
    ∑ x ∈ s, mass s x = 1 := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  calc
    _ = ∑ _x ∈ s, (s.card : ℝ)⁻¹ :=
      sum_congr rfl fun x hx => by simp [mass, hx]
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]

private theorem mass_avg [Fintype α] (s : Finset α) (U : α → ℝ) :
    mean univ (mass s) U = (s.card : ℝ)⁻¹ * ∑ x ∈ s, U x := by
  simp only [mean, mass, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter, mul_sum]

private theorem mean_bound [Fintype α] (s : Finset α) (hs : s.Nonempty) (U : α → ℝ)
    (e : Equiv.Perm α) {c : ℝ} (hu : ∀ x ∈ s, |U (e x) - U x| ≤ c) :
    |mean univ (mass (s.map e.toEmbedding)) U - mean univ (mass s) U| ≤ c := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [mass_avg, mass_avg, card_map, sum_map, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (show 0 ≤ (s.card : ℝ)⁻¹ by positivity)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _x ∈ s, c :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hu)) (by positivity)
    _ = c := by rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

end Uniform

variable {G R S : Type} {M : S → Type}
variable [Fintype S] [∀ i, Fintype (M i)] [DecidableEq S] [DecidableEq G] [DecidableEq R]
variable [Fintype G] [Fintype R]

/-- Assignments agreeing with a on the revealed slots J. -/
def completions (J : Finset S) (a : Assignment G R M) : Finset (Assignment G R M) :=
  univ.filter fun x => ∀ i ∈ J, x.1 i = a.1 i ∧ x.2 i = a.2 i

private theorem mem_compl {J : Finset S} {a x : Assignment G R M} :
    x ∈ completions J a ↔ ∀ i ∈ J, x.1 i = a.1 i ∧ x.2 i = a.2 i := by
  simp [completions]

private theorem self_mem (J : Finset S) (a : Assignment G R M) : a ∈ completions J a :=
  mem_compl.mpr fun _ _ => ⟨rfl, rfl⟩

private theorem same_compl {J : Finset S} {a x : Assignment G R M}
    (hx : x ∈ completions J a) : completions J x = completions J a := by
  ext y
  rw [mem_compl, mem_compl]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [(mem_compl.mp hx i hi).1, (mem_compl.mp hx i hi).2]

private theorem refine_compl (J : Finset S) (a : Assignment G R M) (i : S) :
    completions (insert i J) a ⊆ completions J a := by
  intro x hx
  exact mem_compl.mpr fun j hj => mem_compl.mp hx j (mem_insert_of_mem hj)

private theorem split_mass (J : Finset S) (a : Assignment G R M) (i : S)
    (x : Assignment G R M) :
    mass (completions J a) x = ∑ b ∈ completions J a,
      ((completions J a).card : ℝ)⁻¹ * mass (completions (insert i J) b) x := by
  let K := completions (G := G) (R := R) (M := M) (insert i J)
  rw [← mul_sum]
  by_cases hx : x ∈ completions J a
  · have hsym (b) : mass (K b) x = mass (K x) b := by
      by_cases hb : b ∈ K x
      · have e : K b = K x := same_compl hb
        have hx' : x ∈ K x := self_mem _ _
        rw [e]
        simp [mass, hx', hb]
      · have hx' : x ∉ K b := fun h => hb (by
          rw [show K x = K b from same_compl h]
          exact self_mem _ _)
        simp [mass, hx', hb]
    have hsub : K x ⊆ completions J a := (refine_compl J x i).trans_eq (same_compl hx)
    have hs : ∑ b ∈ K x, mass (K x) b = ∑ b ∈ completions J a, mass (K x) b :=
      sum_subset hsub fun b _ hb => by simp [mass, hb]
    change mass (completions J a) x = _ * ∑ b ∈ completions J a, mass (K b) x
    simp_rw [hsym]
    rw [← hs, mass_total _ ⟨x, self_mem _ _⟩, mul_one]
    simp [mass, hx]
  · have hz : ∑ b ∈ completions J a, mass (K b) x = 0 := by
      refine sum_eq_zero fun b hb => ?_
      have h : x ∉ K b := fun h => hx (by
        rw [← same_compl hb]
        exact refine_compl J b i h)
      simp [mass, h]
    rw [hz, mul_zero]
    simp [mass, hx]

/-- Exchange the choices of b and d at slot i. -/
private def exchange (i : S) (b d : Assignment G R M) :=
  couple i (b.1 i) (d.1 i) (b.2 i) (d.2 i)

omit [Fintype S] [Fintype G] [Fintype R] in
private theorem exchange_inverse (i : S) (b d x : Assignment G R M) :
    exchange i d b (exchange i b d x) = x := by
  apply Prod.ext
  · ext j
    change Equiv.swap (d.1 i) (b.1 i) (Equiv.swap (b.1 i) (d.1 i) (x.1 j)) = x.1 j
    rw [Equiv.swap_comm (d.1 i) (b.1 i)]
    simp
  · funext j
    by_cases h : i = j
    · subst j
      simp [exchange, couple, Equiv.swap_comm (d.2 i) (b.2 i)]
    · simp [exchange, couple, h]

private theorem exchange_mem {J : Finset S} {a b d x : Assignment G R M}
    {i : S} (hi : i ∉ J) (hb : b ∈ completions J a) (hd : d ∈ completions J a)
    (hx : x ∈ completions (insert i J) b) :
    exchange i b d x ∈ completions (insert i J) d := by
  obtain ⟨hg, hu⟩ := mem_compl.mp hx i (mem_insert_self _ _)
  obtain ⟨hg', hu', hrest⟩ := couple_next x i (b.1 i) (d.1 i) (b.2 i) (d.2 i) hg hu
  refine mem_compl.mpr fun j hj => ?_
  rcases mem_insert.mp hj with h | h
  · subst j
    exact ⟨hg', hu'⟩
  · have hj' : i ≠ j := fun e => hi (e.symm ▸ h)
    have he : x ∈ completions J d := by
      rw [same_compl hd, ← same_compl hb]
      exact refine_compl J b i hx
    obtain ⟨hg₁, hu₁⟩ := mem_compl.mp he j h
    have hne : x.1 j ≠ d.1 i := by
      rw [hg₁]
      exact d.1.injective.ne hj'.symm
    obtain ⟨hg₂, hu₂⟩ := hrest j hj' hne
    exact ⟨hg₂.trans hg₁, hu₂.trans hu₁⟩

private theorem exchange_map {J : Finset S} {a b d : Assignment G R M}
    {i : S} (hi : i ∉ J) (hb : b ∈ completions J a) (hd : d ∈ completions J a) :
    (completions (insert i J) b).map (exchange i b d).toEmbedding =
      completions (insert i J) d := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact exchange_mem hi hb hd hy
  · intro hx
    exact ⟨exchange i d b x, exchange_mem hi hd hb hx, exchange_inverse i d b x⟩

private theorem spread_aux (U : Assignment G R M → ℝ) (c : ℝ)
    (hU : ∀ (x : Assignment G R M) (i : S) (b d : Assignment G R M),
      x.1 i = b.1 i → |U (exchange i b d x) - U x| ≤ c)
    {J : Finset S} {a b d : Assignment G R M} {i : S} (hi : i ∉ J)
    (hb : b ∈ completions J a) (hd : d ∈ completions J a) :
    |mean univ (mass (completions (insert i J) b)) U -
     mean univ (mass (completions (insert i J) d)) U| ≤ c := by
  rw [← exchange_map hi hd hb]
  exact mean_bound _ ⟨d, self_mem _ _⟩ U (exchange i d b) fun x hx =>
    hU x i d b (mem_compl.mp hx i (mem_insert_self _ _)).1

private theorem singleton_compl (a : Assignment G R M) : completions univ a = {a} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨self_mem _ _, fun x hx => ?_⟩
  apply Prod.ext
  · ext i
    exact (mem_compl.mp hx i (mem_univ _)).1
  · funext i
    exact (mem_compl.mp hx i (mem_univ _)).2

/-- Repeating a child once per completion assigns the correct mass to its
next-slot choice, with no need to count the completion sets explicitly. -/
private theorem tree_aux (U : Assignment G R M → ℝ) (c : ℝ)
    (hU : ∀ (x : Assignment G R M) (i : S) (b d : Assignment G R M),
      x.1 i = b.1 i → |U (exchange i b d x) - U x| ≤ c)
    (t : Finset S) (a : Assignment G R M) :
    Reveal.Tree.{0, 0} univ U c t.card (mass (completions tᶜ a)) := by
  induction t using Finset.induction_on generalizing a with
  | empty =>
    rw [card_empty, compl_empty, singleton_compl]
    refine Tree.leaf ?_ ?_ ?_
    · intro x _
      unfold mass
      split <;> positivity
    · simp [mass]
    · intro x _ hx
      have he : x = a := by
        by_contra h
        simp [mass, h] at hx
      subst x
      simp [mass_avg]
  | @insert i t hi ih =>
    let J := (insert i t)ᶜ
    have hn : i ∉ J := by simp [J]
    have hJ : insert i J = tᶜ := by
      ext j
      by_cases h : j = i
      · simp [h, hi]
      · simp [J, h]
    rw [card_insert_of_notMem hi]
    refine Tree.branch.{0, 0} (completions J a) (fun _ => ((completions J a).card : ℝ)⁻¹)
      (fun b => mass (completions (insert i J) b)) ?_ ?_ ?_ ?_ ?_
    · intro b _
      positivity
    · have hs : 0 < (completions J a).card := card_pos.mpr ⟨a, self_mem _ _⟩
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
    · exact fun x _ => split_mass J a i x
    · exact fun b hb d hd => spread_aux U c hU hn hb hd
    · intro b _
      rw [hJ]
      exact ih b

variable {D : Type} [Fintype D] [Nonempty G] [Nonempty R]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar payoff for the second assignment given the first array v. -/
def overlap (v : Block G D R → E) (w : (Σ i, M i) → E) (a : Assignment G R M) : ℝ :=
  pairing (project v) (project (raw D w a))

variable (v : Block G D R → E) (w : (Σ i, M i) → E) {Δ : E}
    (hv : ∑ b, v b = scale (Block G D R) • Δ)
    (hw : ∑ m, w m = scale (Block G D R) • Δ)
    {A : ℝ} (hA : 0 ≤ A) (hV : ∀ b, ‖v (.inl b)‖ ≤ A) (hW : ∀ m, ‖w m‖ ≤ A)

include hv hw hA hV hW in
/-- For any compatible next choices the conditional means differ by at most
4 r A², uniformly over the already exposed slots. -/
theorem conditional_spread {J : Finset S} {a b d : Assignment G R M} {i : S}
    (hi : i ∉ J) (hb : b ∈ completions J a) (hd : d ∈ completions J a) :
    |mean univ (mass (completions (insert i J) b)) (overlap v w) -
     mean univ (mass (completions (insert i J) d)) (overlap v w)| ≤
      4 * Fintype.card R * A ^ 2 :=
  spread_aux _ _ (fun x j y z hg =>
    coupled_difference v w hv hw hA hV hW x j (y.1 j) (z.1 j) (y.2 j) (z.2 j) hg) hi hb hd

variable [Nonempty (Assignment G R M)]

include hv hw hA hV hW in
/-- The genuine uniform injection law is a reveal tree with one level per
slot and conditional-mean spread at most 4 r A² at every level. -/
theorem overlap_tree :
    Reveal.Tree.{0, 0} univ (overlap v w) (4 * Fintype.card R * A ^ 2) (Fintype.card S)
      (fun _ => (Fintype.card (Assignment G R M) : ℝ)⁻¹) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Assignment G R M))
  have h := tree_aux (overlap v w) (4 * Fintype.card R * A ^ 2)
    (fun x j y z hg =>
      coupled_difference v w hv hw hA hV hW x j (y.1 j) (z.1 j) (y.2 j) (z.2 j) hg) univ a
  have hm : mass (completions (∅ : Finset S) a) =
      (fun _ => (Fintype.card (Assignment G R M) : ℝ)⁻¹) := by
    funext x
    simp [mass, completions]
  rw [card_univ, compl_univ, hm] at h
  exact h

include hv hw in
/-- The mean at the tree root is exactly the normalization from Appendix C. -/
theorem overlap_mean (hex : ∀ b, v (.inr b) = 0) :
    mean univ (fun _ => (Fintype.card (Assignment G R M) : ℝ)⁻¹) (overlap v w) =
      ‖Δ‖ ^ 2 * Fintype.card D / Fintype.card G := by
  rw [mean, ← mul_sum]
  exact conditional_overlap v w hex hv hw

include hv hw hA hV hW in
/-- The exponential moment bound for the actual conditional injection law. -/
theorem overlap_mgf (hex : ∀ b, v (.inr b) = 0) (t : ℝ) :
    (∑ x : Assignment G R M,
      (Fintype.card (Assignment G R M) : ℝ)⁻¹ * Real.exp (t * overlap v w x)) ≤
    Real.exp (t * (‖Δ‖ ^ 2 * Fintype.card D / Fintype.card G) +
      Fintype.card S * ((t * (4 * Fintype.card R * A ^ 2)) ^ 2 / 2)) := by
  have h := mgf (overlap_tree v w hv hw hA hV hW) t
  rw [overlap_mean v w hv hw hex] at h
  exact h

include hv hw hA hV hW in
/-- A two-sided exponential test under explicit bounds for the mean and
sum of squared conditional spreads at scale r. -/
theorem overlap_tests (hex : ∀ b, v (.inr b) = 0) {r C B : ℝ} (hr : 0 < r)
    (hmean : |‖Δ‖ ^ 2 * Fintype.card D / Fintype.card G| ≤ C * r)
    (hvar : (Fintype.card S : ℝ) * (4 * Fintype.card R * A ^ 2) ^ 2 ≤ B * r ^ 2)
    (k : ℕ) :
    (∑ x : Assignment G R M, (Fintype.card (Assignment G R M) : ℝ)⁻¹ *
      (Real.exp (k * (overlap v w x / r)) + Real.exp (k * (-overlap v w x / r)))) ≤
    2 * Real.exp (k * C + (k : ℝ) ^ 2 * B / 2) := by
  refine tests (overlap_tree v w hv hw hA hV hW) hr ?_ hvar k
  rw [overlap_mean v w hv hw hex]
  exact hmean

#print axioms conditional_spread
#print axioms overlap_tree
#print axioms overlap_mean
#print axioms overlap_mgf
#print axioms overlap_tests

end Dasef.Projection

namespace Dasef.Projection

open Finset

/-!
## Arbitrary independent mixing over packings

P indexes the packings. Use a common slot set S, allowing empty slots.
The number and identities of the moves at each slot may vary with p.
-/

abbrev Draw (G R : Type) {P S : Type} (M : P → S → Type) :=
  Σ p : P, Assignment G R (M p)

variable (G D R : Type) {P S : Type} [Fintype S] [DecidableEq S]
  [Fintype G] [Fintype D] [Fintype R]
  (M : P → S → Type) [∀ p i, Fintype (M p i)] (q : P → ℝ)

/-- First select the packing and then its uniform assignment. -/
def weights (x : Draw G R M) : ℝ :=
  q x.1 * (Fintype.card (Assignment G R (M x.1)) : ℝ)⁻¹

theorem weights_nonneg (hq₀ : ∀ p, 0 ≤ q p) (x : Draw G R M) :
    0 ≤ weights G R M q x := mul_nonneg (hq₀ x.1) (by positivity)

variable [Fintype P] [∀ p, Nonempty (Assignment G R (M p))]

theorem weights_total (hq : ∑ p, q p = 1) : ∑ x, weights G R M q x = 1 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ hq
  refine sum_congr rfl fun p _ => ?_
  have hn : (Fintype.card (Assignment G R (M p)) : ℝ) ≠ 0 := by positivity
  change (∑ _ : Assignment G R (M p), q p * (Fintype.card (Assignment G R (M p)) : ℝ)⁻¹)
      = q p
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ hn, mul_one]

variable [DecidableEq G] [DecidableEq R]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Project after extending by zero to all excluded groups. -/
def shifts {M : P → S → Type} [∀ p i, Fintype (M p i)]
    (w : ∀ p, (Σ i, M p i) → E) (x : Draw G R M) : Block G D R → E :=
  project (raw D (w x.1) x.2)

/-- Two-sided tests for every first draw and any probability law q on
packings. No union bound over the packings is taken. -/
theorem mixed_tests [Nonempty G] [Nonempty R]
    (w : ∀ p, (Σ i, M p i) → E) (hq : ∑ p, q p = 1) (hq₀ : ∀ p, 0 ≤ q p)
    {Δ : E} (hw : ∀ p, ∑ m, w p m = scale (Block G D R) • Δ)
    {A : ℝ} (hA : 0 ≤ A) (hW : ∀ p m, ‖w p m‖ ≤ A)
    {r C B : ℝ} (hr : 0 < r)
    (hmean : |‖Δ‖ ^ 2 * Fintype.card D / Fintype.card G| ≤ C * r)
    (hvar : (Fintype.card S : ℝ) * (4 * Fintype.card R * A ^ 2) ^ 2 ≤ B * r ^ 2)
    (k : ℕ) (x : Draw G R M) :
    (∑ y, weights G R M q y *
      (Real.exp (k * (pairing (shifts G D R w x) (shifts G D R w y) / r)) +
       Real.exp (k * (-pairing (shifts G D R w x) (shifts G D R w y) / r)))) ≤
    2 * Real.exp (k * C + (k : ℝ) ^ 2 * B / 2) := by
  let v := raw D (w x.1) x.2
  have hv : ∑ b, v b = scale (Block G D R) • Δ :=
    (sum_raw D (w x.1) x.2).trans (hw x.1)
  have hV (b : G × R) : ‖v (.inl b)‖ ≤ A := norm_load_le _ _ hA (hW x.1) b
  have hex (b : D × R) : v (.inr b) = 0 := rfl
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ p, q p * (2 * Real.exp (k * C + (k : ℝ) ^ 2 * B / 2)) := by
      refine sum_le_sum fun p _ => ?_
      have hp := overlap_tests v (w p) hv (hw p) hA hV (hW p) hex hr hmean hvar k
      have h := mul_le_mul_of_nonneg_left hp (hq₀ p)
      rw [mul_sum] at h
      simpa only [weights, shifts, overlap, v, mul_assoc] using h
    _ = _ := by rw [← sum_mul, hq, one_mul]

#print axioms weights_nonneg
#print axioms weights_total
#print axioms mixed_tests

end Dasef.Projection
