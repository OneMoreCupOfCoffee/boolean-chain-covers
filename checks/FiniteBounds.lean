import FiniteCover
import FiniteRange
import Seal

/- Finite endpoint checks and a division-free form of the conclusion.
The layer injection adapts BalanceCover.lean to arbitrary profiles with
positive interior parts. The first and last parts may be zero. -/
namespace Review
open Dasef Finset Filter
open scoped Classical Topology

theorem layer_le_size {r n k : ℕ} {m : Fin (r + 1) → ℕ}
    (hm : m ∈ gapProfiles r n) (hk : k ∈ feasibleCoverSizes r n) :
    Nat.multinomial univ m ≤ k := by
  obtain ⟨F, nested, covers, rfl⟩ := hk
  let W := Layers.words (Fin n) m
  have tally (x : W) : Layers.tally x.val = m := (Layers.mem_words m _).mp x.property
  have strict (x : W) : StrictMono (Balance.flag x.val) := by
    intro i j hij
    show Balance.flag x.val i ⊂ Balance.flag x.val j
    refine ⟨fun k h => (Balance.mem_flag _ _ _).mpr
      (((Balance.mem_flag _ _ _).mp h).trans hij.le), ?_⟩
    intro reverse
    let c : Fin (r+1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have pos : 0 < Layers.tally x.val c := by
      rw [tally]
      exact hm.2 c (lt_of_le_of_lt (Nat.zero_le i.val) hij) j.isLt
    rw [Layers.tally, Fintype.card_subtype] at pos
    obtain ⟨u, hu⟩ := card_pos.mp pos
    have hit : x.val u = c := (mem_filter.mp hu).2
    have mem : u ∈ Balance.flag x.val j := (Balance.mem_flag _ _ _).mpr (by rw [hit])
    have le := (Balance.mem_flag _ _ _).mp (reverse mem)
    rw [hit] at le
    exact hij.not_ge le
  have assign (x : W) := covers _ (strict x)
  let pick : ↥W → ↥F := fun x => ⟨(assign x).choose, (assign x).choose_spec.1⟩
  have hit (x : W) : ∀ i, Balance.flag x.val i ∈ (pick x).val := (assign x).choose_spec.2
  have inj : Function.Injective pick := by
    intro x y eq
    exact Subtype.ext (Balance.one_per_layer (nested _ (pick y).property) x.val y.val
      ((tally x).trans (tally y).symm) (by rw [← eq]; exact hit x) (hit y))
  have count := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_coe, Fintype.card_coe] at count
  have size : W.card = Nat.multinomial univ m :=
    Layers.words_card m (by rw [Fintype.card_fin]; exact hm.1)
  exact size.symm.le.trans count

theorem finite_bounds {r n : ℕ} (hr : 0 < r) (hn : r ≤ n + 1) :
    largestLayer r n ≤ coverSize r n ∧ coverSize r n ≤ n.factorial := by
  obtain ⟨m, sum, interior, value⟩ := (largestLayer_max hr hn).1
  constructor
  · rw [← value]
    exact layer_le_size (m := m) ⟨sum,interior⟩ (coverSize_isLeast r n).1
  · obtain ⟨P, hP, _⟩ := FlagLimit.attained false r n
    have F := (FlagLimit.to_chains hP).1
    have h : (P.image Balance.prefixes).card ∈ feasibleCoverSizes r n :=
      ⟨_, F.1, F.2, rfl⟩
    apply ((coverSize_isLeast r n).2 h).trans
    apply card_image_le.trans
    simpa only [Fintype.card_perm, Fintype.card_fin] using P.card_le_univ

theorem cover_boundary (n : ℕ) : coverSize (n+1) n = n.factorial := by
  obtain ⟨lo,hi⟩ := finite_bounds (Nat.succ_pos n) (le_refl _)
  exact le_antisymm hi ((largestLayer_boundary n).symm.le.trans lo)

/-- A direct test of the quantifiers. For each tolerance and every large
enough ground set, there is a maximizing profile and one covering family
within the specified budget. No division or infimum occurs in the claim. -/
theorem concrete_cover (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (m : Fin (r+1) → ℕ) (F : Finset (Finset (Finset (Fin n)))),
       m ∈ gapProfiles r n ∧
       (∀ a ∈ gapProfiles r n, Nat.multinomial univ a ≤ Nat.multinomial univ m) ∧
       (∀ C ∈ F, ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧
       (∀ P : Finset (Finset (Fin n)), P.card = r →
        (∀ A ∈ P, ∀ B ∈ P, A ⊆ B ∨ B ⊆ A) → ∃ C ∈ F, P ⊆ C) ∧
       Nat.multinomial univ m ≤ F.card ∧
       (F.card : ℝ) ≤ (1 + ε) * (Nat.multinomial univ m : ℝ) := by
  have lim := certified.1 r hr
  have eventually := lim.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop r, eventually] with n hn he
  have pos : 0 < r := by omega
  have range : r ≤ n + 1 := by omega
  obtain ⟨m, total, gaps, val⟩ := (largestLayer_max pos range).1
  obtain ⟨F, nested, hit, size⟩ := (coverSize_isLeast r n).1
  refine ⟨m, F, ⟨total,gaps⟩, ?_, nested, (coverage_iff F).mp hit, ?_, ?_⟩
  · intro a ha
    rw [val]
    exact (largestLayer_max pos range).2 ⟨a,ha.1,ha.2,rfl⟩
  · rw [size,val]
    exact (finite_bounds pos range).1
  · rw [size,val]
    have p : 0 < (largestLayer r n : ℝ) := by exact_mod_cast largestLayer_positive pos range
    exact ((div_lt_iff₀ p).mp he).le

#print axioms layer_le_size
#print axioms finite_bounds
#print axioms cover_boundary
#print axioms concrete_cover
end Review
