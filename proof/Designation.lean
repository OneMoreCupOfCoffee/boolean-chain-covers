import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Appendix D, fixed schedule

Each marker coordinate is a cut and a residue. Each block coordinate is a cut
and a band. The order of a block relative to the target is local to its cut.
The start layer may impose arbitrary joint constraints on the counts.
-/

noncomputable section
open Finset

namespace Dasef.Designation

/-- Uniform finite average. An empty choice kills a path, without reweighting survivors. -/
def draw {α : Type} (s : Finset α) (g : α → ℝ) : ℝ :=
  (∑ x ∈ s, g x) / s.card

theorem draw_const {α : Type} {s : Finset α} (h : s.Nonempty) (c : ℝ) :
    draw s (fun _ => c) = c := by
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  rw [draw, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]

theorem draw_nonneg {α : Type} (s : Finset α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ draw s g :=
  div_nonneg (sum_nonneg fun x _ => hg x) (Nat.cast_nonneg _)

/-! ## Single-site marker moves -/

/-- At a fixed residue, the state consists of the sites with the smaller label.
Every move picks one uniform site still carrying the larger label. -/
def moves {f : ℕ} (g : Finset (Fin f) → ℝ) : ℕ → Finset (Fin f) → ℝ
  | 0, X => g X
  | t + 1, X => draw (univ \ X) (fun x => moves g t (insert x X))

private theorem count_unused {f : ℕ} (X : Finset (Fin f)) :
    (univ \ X).card = f - X.card := by
  rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin]

private theorem count_bound {f : ℕ} (X : Finset (Fin f)) : X.card ≤ f := by
  simpa using card_le_card (subset_univ X)

/-- Future moves contribute mass one precisely when resources suffice. -/
theorem survival {f : ℕ} (v : ℕ) (A : Finset (Fin f)) :
    moves (fun _ => 1) v A = if A.card + v ≤ f then 1 else 0 := by
  induction v generalizing A with
  | zero => simp [moves, count_bound]
  | succ v ih =>
    rw [moves]
    by_cases h : A.card + (v + 1) ≤ f
    · have hp : (univ \ A).Nonempty := card_pos.mp (by rw [count_unused]; omega)
      rw [ite_eq_left h]
      refine Eq.trans ?_ (draw_const hp 1)
      unfold draw
      congr 1
      refine sum_congr rfl fun x hx => ?_
      change moves (fun _ => 1) v (insert x A) = 1
      rw [ih, card_insert_of_notMem (mem_sdiff.mp hx).2, ite_eq_left (by omega)]
    · rw [ite_eq_right h, draw]
      suffices (∑ x ∈ univ \ A, moves (fun _ => 1) v (insert x A)) = 0 by
        rw [this, zero_div]
      refine sum_eq_zero fun x hx => ?_
      rw [ih, card_insert_of_notMem (mem_sdiff.mp hx).2, ite_eq_right (by omega)]

private theorem choose_step {n t : ℕ} (h : t + 1 ≤ n) :
    (↑(t + 1 : ℕ) * (1 / (((n - 1).choose t : ℕ) : ℝ))) / n =
      1 / (n.choose (t + 1) : ℝ) := by
  have eq : n.choose (t + 1) * (t + 1) = n * (n - 1).choose t := by
    simpa using (Nat.choose_mul (n := n) (k := t + 1) (s := 1) (by omega))
  have h₁ : ((n - 1).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : t ≤ n - 1)).ne'
  have h₂ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₃ : (n.choose (t + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  rw [mul_one_div, div_div, div_eq_div_iff (mul_ne_zero h₁ h₂) h₃, one_mul, mul_comm,
    mul_comm _ (n : ℝ)]
  exact_mod_cast eq

/-- The unordered set after sequential sampling. The event is impossible unless
the initial sites persist and exactly the requested number have been added. -/
theorem moves_hit {f : ℕ} (A : Finset (Fin f)) (t : ℕ) (X : Finset (Fin f)) :
    moves (fun Y => if Y = A then 1 else 0) t X =
      if X ⊆ A ∧ X.card + t = A.card then 1 / ((f - X.card).choose t : ℝ) else 0 := by
  induction t generalizing X with
  | zero =>
    have eq : (X ⊆ A ∧ X.card = A.card) ↔ X = A :=
      ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge, by rintro rfl; simp⟩
    simp [moves, eq]
  | succ t ih =>
    rw [moves, draw, count_unused]
    by_cases h : X ⊆ A ∧ X.card + (t + 1) = A.card
    · rw [ite_eq_left h]
      have hp := count_bound A
      have split :
          (∑ x ∈ univ \ X, moves (fun Y => if Y = A then 1 else 0) t (insert x X)) =
          ∑ x ∈ univ \ X, if x ∈ A then 1 / (((f - X.card - 1).choose t : ℕ) : ℝ) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [ih, card_insert_of_notMem (mem_sdiff.mp hx).2]
        have he : X.card + 1 + t = A.card := by omega
        simp only [insert_subset_iff, h.1, he, and_true, Nat.sub_sub]
      have hf : (univ \ X).filter (· ∈ A) = A \ X := by
        ext x
        simp [and_comm]
      rw [split, ← sum_filter, hf, sum_const, nsmul_eq_mul, card_sdiff_of_subset h.1,
        show A.card - X.card = t + 1 by omega]
      exact choose_step (by omega)
    · rw [ite_eq_right h]
      suffices (∑ x ∈ univ \ X, moves (fun Y => if Y = A then 1 else 0) t (insert x X)) = 0 by
        rw [this, zero_div]
      refine sum_eq_zero fun x hx => ?_
      rw [ih, card_insert_of_notMem (mem_sdiff.mp hx).2, ite_eq_right]
      exact fun hx' => h ⟨(insert_subset_iff.mp hx'.1).2, by omega⟩

/-- The remaining positions of this residue, carrying neither of the two
moving letters, are frozen and excluded from f. -/
structure Marker where
  f : ℕ
  A : Finset (Fin f)
  u : ℕ
  v : ℕ

namespace Marker

variable (m : Marker)

def a : ℕ := m.A.card

def b : ℕ := m.f - m.a

def ratio : ℝ := (m.a.choose m.u : ℝ) / ((m.b + m.u).choose m.u : ℝ)

theorem ratio_nonneg : 0 ≤ m.ratio := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- First hit the target, then survive any remaining boundary moves. -/
def mass (X : Finset (Fin m.f)) : ℝ :=
  moves (fun Y => if Y = m.A then moves (fun _ => 1) m.v Y else 0) m.u X

theorem mass_eq (X : Finset (Fin m.f)) :
    m.mass X = if m.v ≤ m.b ∧ X ⊆ m.A ∧ X.card + m.u = m.a
      then 1 / ((m.b + m.u).choose m.u : ℝ) else 0 := by
  have ha : m.a ≤ m.f := count_bound m.A
  have hv : m.A.card + m.v ≤ m.f ↔ m.v ≤ m.b := by
    change m.a + m.v ≤ m.f ↔ m.v ≤ m.f - m.a
    omega
  unfold mass
  by_cases h : m.v ≤ m.b
  · have g : (fun Y => if Y = m.A then moves (fun _ => 1) m.v Y else 0) =
        (fun Y => if Y = m.A then 1 else 0) := by
      funext Y
      by_cases hy : Y = m.A
      · simp [hy, survival, hv, h]
      · simp [hy]
    rw [g, moves_hit]
    simp only [h, true_and, a]
    split
    next hX =>
      have hd : m.f - X.card = m.b + m.u := by
        change X ⊆ m.A ∧ X.card + m.u = m.a at hX
        unfold b
        omega
      rw [hd]
    next => rfl
  · have g : (fun Y => if Y = m.A then moves (fun _ => 1) m.v Y else 0) =
        (fun _ => 0) := by
      funext Y
      by_cases hy : Y = m.A
      · simp [hy, survival, hv, h]
      · simp [hy]
    have hg : ∀ t (W : Finset (Fin m.f)), moves (fun _ => 0) t W = 0 := by
      intro t
      induction t with
      | zero => intro; rfl
      | succ t ih => intro; simp [moves, draw, ih]
    simp [g, h, hg]

/-- The reverse weight counts every predecessor, including repeated or zero residues. -/
theorem sum_mass (hu : m.u ≤ m.a) (hv : m.v ≤ m.b) :
    (∑ X, m.mass X) = m.ratio := by
  have eq : univ.filter (fun X => X ⊆ m.A ∧ X.card + m.u = m.a) =
      m.A.powersetCard (m.a - m.u) := by
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
    exact and_congr_right fun _ => by omega
  simp only [mass_eq, hv, true_and]
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard, mul_one_div]
  change (m.a.choose (m.a - m.u) : ℝ) / _ = _
  rw [Nat.choose_symm hu]
  rfl

end Marker

/-! ## Resampling on a band -/

inductive Request (f c : ℕ) where
  | earlier (H : Finset (Fin f))
  | current (h : Fin c)
  | later (G : Finset (Fin f))

/-- The owner map assigns each set in the band to its unique intersecting chain.
Values outside the band are ignored. Every chain meets the pivot rank. -/
structure Block where
  f : ℕ
  k : ℕ
  w : ℕ
  c : ℕ
  feasible : k + w ≤ f
  owner : Finset (Fin f) → Fin c
  comparable : ∀ X Y, k ≤ X.card → X.card ≤ k + w → k ≤ Y.card → Y.card ≤ k + w →
    owner X = owner Y → X ⊆ Y ∨ Y ⊆ X
  pivot : ℕ
  band : k ≤ pivot ∧ pivot ≤ k + w
  cross : ∀ d, ∃ X : Finset (Fin f), X.card = pivot ∧ owner X = d
  first : Fin c → Finset (Fin f)
  last : Fin c → Finset (Fin f)
  first_ok : ∀ d, k ≤ (first d).card ∧ owner (first d) = d
  last_ok : ∀ d, (last d).card ≤ k + w ∧ owner (last d) = d
  spans : ∀ X, k ≤ X.card → X.card ≤ k + w → first (owner X) ⊆ X ∧ X ⊆ last (owner X)
  request : Request f c

namespace Block

variable (p : Block)

/-- A chain has at most one set of a given rank, so the image of that rank
under the owner map counts the chains meeting it. -/
theorem rank_count {t : ℕ} (ht : p.k ≤ t ∧ t ≤ p.k + p.w) :
    (((univ : Finset (Fin p.f)).powersetCard t).image p.owner).card = p.f.choose t := by
  have inj : Set.InjOn p.owner ↑((univ : Finset (Fin p.f)).powersetCard t) := by
    intro X hX Y hY h
    have hx := (mem_powersetCard.mp hX).2
    have hy := (mem_powersetCard.mp hY).2
    rcases p.comparable X Y (by omega) (by omega) (by omega) (by omega) h with hxy | hyx
    · exact eq_of_subset_of_card_le hxy (by omega)
    · exact (eq_of_subset_of_card_le hyx (by omega)).symm
  rw [card_image_of_injOn inj, card_powersetCard, card_univ, Fintype.card_fin]

/-- The number of chain choices equals the maximum layer size of the band. -/
theorem chain_count :
    p.f.choose p.pivot = p.c ∧ ∀ t, p.k ≤ t → t ≤ p.k + p.w → p.f.choose t ≤ p.c := by
  constructor
  · have all : ((univ : Finset (Fin p.f)).powersetCard p.pivot).image p.owner = univ := by
      ext d
      obtain ⟨X, hX, hd⟩ := p.cross d
      exact iff_of_true (mem_image.mpr ⟨X, mem_powersetCard.mpr ⟨subset_univ X, hX⟩, hd⟩)
        (mem_univ d)
    rw [← p.rank_count p.band, all, card_univ, Fintype.card_fin]
  · intro t ht ht'
    rw [← p.rank_count ⟨ht, ht'⟩]
    exact count_bound _

theorem c_pos : 0 < p.c := Fin.pos (p.owner ∅)

/-- Possible extensions at the two ends, after selecting a chain. -/
def lows (d : Fin p.c) := (p.first d).powersetCard p.k

def highs (d : Fin p.c) :=
  ((univ : Finset (Fin p.f)).powersetCard (p.k + p.w)).filter (p.last d ⊆ ·)

theorem lows_card (d : Fin p.c) :
    (p.lows d).card = (p.first d).card.choose p.k := card_powersetCard _ _

theorem highs_card (d : Fin p.c) :
    (p.highs d).card = (p.f - (p.last d).card).choose (p.k + p.w - (p.last d).card) := by
  rw [highs, card_filter_powersetCard_subset _ _ _ (subset_univ _) (p.last_ok d).1,
    card_univ, Fintype.card_fin]

theorem lows_nonempty (d : Fin p.c) : (p.lows d).Nonempty :=
  powersetCard_nonempty.mpr (p.first_ok d).1

theorem highs_nonempty (d : Fin p.c) : (p.highs d).Nonempty := by
  rw [← card_pos, p.highs_card]
  exact Nat.choose_pos (Nat.sub_le_sub_right p.feasible _)

/-- The probability of one designated element under a finite uniform law. -/
def point {α : Type} [DecidableEq α] (s : Finset α) (x : α) : ℝ :=
  if x ∈ s then 1 / (s.card : ℝ) else 0

theorem point_nonneg {α : Type} [DecidableEq α] (s : Finset α) (x : α) :
    0 ≤ point s x := by
  unfold point
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem draw_point {α : Type} [DecidableEq α] (s : Finset α) (x : α) :
    draw s (fun y => if y = x then 1 else 0) = point s x := by
  by_cases h : x ∈ s <;> simp [draw, point, h]

/-- Endpoint laws at the fixed orientation, including short chain pieces. -/
def upper (H : Finset (Fin p.f)) : ℝ := draw univ fun d => point (p.highs d) H

def lower (G : Finset (Fin p.f)) : ℝ := draw univ fun d => point (p.lows d) G

theorem upper_nonneg (H : Finset (Fin p.f)) : 0 ≤ p.upper H :=
  draw_nonneg _ _ fun _ => point_nonneg _ _

theorem lower_nonneg (G : Finset (Fin p.f)) : 0 ≤ p.lower G :=
  draw_nonneg _ _ fun _ => point_nonneg _ _

def factor : ℝ :=
  match p.request with
  | .earlier H => p.upper H
  | .current _ => 1 / (p.c : ℝ)
  | .later G => p.lower G

theorem factor_nonneg : 0 ≤ p.factor := by
  unfold factor
  split
  · exact p.upper_nonneg _
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact p.lower_nonneg _

def starts : ℝ := (p.f.choose p.k : ℝ)

theorem starts_nonneg : 0 ≤ p.starts := Nat.cast_nonneg _

/-- Inspect the entire result of the chain draw and the two endpoint draws. -/
def hit (d : Fin p.c) (L U : Finset (Fin p.f)) : ℝ :=
  match p.request with
  | .earlier H => if U = H then 1 else 0
  | .current h => if d = h then 1 else 0
  | .later G => if L = G then 1 else 0

def resample : ℝ :=
  draw univ fun d => draw (p.lows d) fun L => draw (p.highs d) fun U => p.hit d L U

/-- Integrate out both endpoints for a current request, and exactly one for
each other request. No hypothesis that the chain reaches a band endpoint. -/
theorem resample_eq : p.resample = p.factor := by
  unfold resample hit factor
  cases h : p.request with
  | earlier H =>
    simp only [draw_point, draw_const (p.lows_nonempty _)]
    rfl
  | current d =>
    simp only [draw_const (p.highs_nonempty _), draw_const (p.lows_nonempty _), draw_point]
    simp [point]
  | later G =>
    simp only [draw_const (p.highs_nonempty _), draw_point]
    rfl

/-- The original subset is discarded once its size has been checked. -/
def mass (X : Finset (Fin p.f)) : ℝ :=
  if X.card = p.k then p.resample else 0

theorem sum_mass : (∑ X, p.mass X) = p.starts * p.factor := by
  have eq : univ.filter (fun X : Finset (Fin p.f) => X.card = p.k) =
      univ.powersetCard p.k := by
    ext X
    simp
  unfold mass
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin, p.resample_eq]
  rfl

end Block

/-! ## The uniform initial layer and independent draws -/

/-- The count constraints need not factor. The other words fail the target's
frozen data, but are still included in the sampling denominator. -/
structure Layer (Z I : Type) where
  other : ℕ
  allowed : (Z → ℕ) → (I → ℕ) → Prop

variable {Z I : Type} [Fintype Z] [Fintype I] [DecidableEq Z] [DecidableEq I]
  (m : Z → Marker) (p : I → Block) (L : Layer Z I)

abbrev MarkerState {Z : Type} (m : Z → Marker) := (z : Z) → Finset (Fin (m z).f)

abbrev BlockState {I : Type} (p : I → Block) := (i : I) → Finset (Fin (p i).f)

open scoped Classical in
def initialCount : ℕ :=
  L.other + ∑ X : MarkerState m, ∑ Y : BlockState p,
    if L.allowed (fun z => (X z).card) (fun i => (Y i).card) then 1 else 0

open scoped Classical in
/-- Each matching initial word is equally likely. Conditional on this word, the
single-site marker dynamics and the block draws are independent. -/
def probability : ℝ :=
  (1 / (initialCount m p L : ℝ)) * ∑ X : MarkerState m, ∑ Y : BlockState p,
    if L.allowed (fun z => (X z).card) (fun i => (Y i).card)
    then (∏ z, (m z).mass (X z)) * ∏ i, (p i).mass (Y i)
    else 0

private theorem exists_state {f k : ℕ} (h : k ≤ f) :
    ∃ X : Finset (Fin f), X.card = k := by
  have he : ((univ : Finset (Fin f)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa)
  obtain ⟨X, hX⟩ := he
  exact ⟨X, (mem_powersetCard.mp hX).2⟩

theorem initialCount_pos
    (ha : L.allowed (fun z => (m z).a - (m z).u) (fun i => (p i).k)) :
    0 < initialCount m p L := by
  classical
  have hm : ∀ z, ∃ X : Finset (Fin (m z).f), X.card = (m z).a - (m z).u :=
    fun z => exists_state ((Nat.sub_le _ _).trans (count_bound (m z).A))
  have hi : ∀ i, ∃ Y : Finset (Fin (p i).f), Y.card = (p i).k :=
    fun i => exists_state ((Nat.le_add_right _ _).trans (p i).feasible)
  obtain ⟨X, hX⟩ := Classical.axiomOfChoice hm
  obtain ⟨Y, hY⟩ := Classical.axiomOfChoice hi
  unfold initialCount
  apply Nat.add_pos_right
  apply lt_of_lt_of_le _ (single_le_sum (f := fun W : MarkerState m =>
    ∑ V : BlockState p, if L.allowed (fun z => (W z).card) (fun i => (V i).card) then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ X))
  apply lt_of_lt_of_le _ (single_le_sum (f := fun V : BlockState p =>
    if L.allowed (fun z => (X z).card) (fun i => (V i).card) then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ Y))
  rw [funext hX, funext hY, ite_eq_left ha]
  exact Nat.one_pos

omit [DecidableEq Z] [DecidableEq I] in
/-- Ineligible count vectors automatically have zero target weight. No
independence of the starting counts is needed. -/
theorem unsupported
    (ha : L.allowed (fun z => (m z).a - (m z).u) (fun i => (p i).k))
    (X : MarkerState m) (Y : BlockState p)
    (h : ¬ L.allowed (fun z => (X z).card) (fun i => (Y i).card)) :
    (∏ z, (m z).mass (X z)) * (∏ i, (p i).mass (Y i)) = 0 := by
  by_cases hx : ∀ z, (X z).card = (m z).a - (m z).u
  · by_cases hy : ∀ i, (Y i).card = (p i).k
    · exact (h (by rw [funext hx, funext hy]; exact ha)).elim
    obtain ⟨i, hi⟩ := not_forall.mp hy
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [Block.mass, hi]))
  obtain ⟨z, hz⟩ := not_forall.mp hx
  apply mul_eq_zero_of_left
  apply prod_eq_zero (mem_univ z)
  rw [Marker.mass_eq, ite_eq_right]
  intro hz'
  omega

/-- Appendix D, conditional on a compatible fixed schedule. The final product
takes its case separately in every block, including mixed collision slots. -/
theorem exact_designation
    (hu : ∀ z, (m z).u ≤ (m z).a)
    (hv : ∀ z, (m z).v ≤ (m z).b)
    (ha : L.allowed (fun z => (m z).a - (m z).u) (fun i => (p i).k)) :
    probability m p L = (1 / (initialCount m p L : ℝ)) * (∏ z, (m z).ratio) *
      (∏ i, (p i).starts) * ∏ i, (p i).factor := by
  classical
  have isolate (X : MarkerState m) (Y : BlockState p) :
      (if L.allowed (fun z => (X z).card) (fun i => (Y i).card)
      then (∏ z, (m z).mass (X z)) * ∏ i, (p i).mass (Y i)
      else 0) = (∏ z, (m z).mass (X z)) * ∏ i, (p i).mass (Y i) := by
    split
    · rfl
    next h => exact (unsupported m p L ha X Y h).symm
  have marker_sum (z : Z) := (m z).sum_mass (hu z) (hv z)
  unfold probability
  simp only [isolate, ← mul_sum, ← sum_mul]
  rw [← Fintype.prod_sum (fun z X => (m z).mass X),
    ← Fintype.prod_sum (fun i Y => (p i).mass Y)]
  simp only [marker_sum, Block.sum_mass, prod_mul_distrib, mul_assoc]

theorem impossible_marker (z : Z) (h : (m z).a < (m z).u ∨ (m z).b < (m z).v) :
    probability m p L = 0 := by
  classical
  unfold probability
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun X _ => sum_eq_zero fun Y _ => ?_
  split
  · apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ z)
    rw [Marker.mass_eq, ite_eq_right]
    intro hc
    omega
  · rfl

/-! ## Restoring the low ranks and marker sums -/

/-- A joint rank and hash vector can be valued in any cancellative commutative
additive monoid. Each moving position contributes its coordinate's weight. -/
structure Constraints (Z I S : Type) where
  frozen : S
  initial : S
  marker : Z → S
  block : I → S

def Block.earlierSteps (p : Block) : ℕ :=
  match p.request with
  | .earlier _ => p.w
  | _ => 0

namespace Constraints

variable {S : Type} [AddCancelCommMonoid S] (g : Constraints Z I S)

def total (x : Z → ℕ) (y : I → ℕ) : S :=
  g.frozen + (∑ z, x z • g.marker z) + ∑ i, y i • g.block i

def layer (other : ℕ) : Layer Z I :=
  ⟨other, fun x y => g.total x y = g.initial⟩

def shift : S :=
  (∑ z, (m z).u • g.marker z) + ∑ i, (p i).earlierSteps • g.block i

omit [DecidableEq Z] [DecidableEq I] in
/-- Completing the current skeleton to its band starts and undoing the
earlier boundary and within-band moves restores every prescribed component. -/
theorem restore (other : ℕ) (hu : ∀ z, (m z).u ≤ (m z).a)
    (ht : g.total (fun z => (m z).a) (fun i => (p i).k + (p i).earlierSteps) =
      g.initial + shift m p g) :
    (g.layer other).allowed (fun z => (m z).a - (m z).u) (fun i => (p i).k) := by
  have hm (z : Z) :
      ((m z).a - (m z).u) • g.marker z + (m z).u • g.marker z = (m z).a • g.marker z := by
    rw [← add_nsmul, Nat.sub_add_cancel (hu z)]
  change g.total _ _ = g.initial
  apply add_right_cancel (b := shift m p g)
  refine Eq.trans ?_ ht
  unfold total shift
  simp only [add_nsmul, sum_add_distrib, ← hm]
  ac_rfl

end Constraints

#print axioms draw_const
#print axioms draw_nonneg
#print axioms Marker.ratio_nonneg
#print axioms Marker.mass_eq
#print axioms Block.rank_count
#print axioms Block.c_pos
#print axioms Block.lows_card
#print axioms Block.highs_card
#print axioms Block.lows_nonempty
#print axioms Block.highs_nonempty
#print axioms Block.point_nonneg
#print axioms Block.draw_point
#print axioms Block.upper_nonneg
#print axioms Block.lower_nonneg
#print axioms Block.factor_nonneg
#print axioms Block.starts_nonneg
#print axioms unsupported
#print axioms impossible_marker
#print axioms Constraints.restore
#print axioms survival
#print axioms moves_hit
#print axioms Marker.sum_mass
#print axioms Block.chain_count
#print axioms Block.resample_eq
#print axioms Block.sum_mass
#print axioms initialCount_pos
#print axioms exact_designation

end Dasef.Designation
