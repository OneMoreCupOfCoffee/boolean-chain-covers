import Unindexed

/-! Finite content of the numerator, checked independently of the asymptotic proof.
For r = 0 there is one empty flag. The paper considers positive lengths. -/
namespace Review

/-- Candidate sizes of families covering every strict flag by a single chain. -/
def feasibleCoverSizes (r n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ family : Finset (Finset (Finset (Fin n))),
    (∀ chain ∈ family, ∀ A ∈ chain, ∀ B ∈ chain, A ⊆ B ∨ B ⊆ A) ∧
    (∀ flag : Fin r → Finset (Fin n), StrictMono flag →
      ∃ chain ∈ family, ∀ j, flag j ∈ chain) ∧ family.card = k}

/-- The infimum is attained and no feasible family is smaller. -/
theorem coverSize_isLeast (r n : ℕ) :
    IsLeast (feasibleCoverSizes r n) (coverSize r n) := by
  classical
  let chains := Finset.univ.filter fun C : Finset (Finset (Fin n)) =>
    ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A
  have feasible : (feasibleCoverSizes r n).Nonempty := by
    refine ⟨chains.card, chains, ?_, ?_, rfl⟩
    · exact fun _ hc => (Finset.mem_filter.mp hc).2
    · apply (coverage_iff chains).mpr
      intro P _ comparable
      exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, comparable⟩, Finset.Subset.refl _⟩
  change IsLeast (feasibleCoverSizes r n) (sInf (feasibleCoverSizes r n))
  exact ⟨Nat.sInf_mem feasible, fun _ hk => Nat.sInf_le hk⟩

/-- The ranks of a strict flag are distinct and range from zero through n. -/
theorem flag_length_le {r n : ℕ} {flag : Fin r → Finset (Fin n)}
    (hf : StrictMono flag) : r ≤ n + 1 := by
  let rank : Fin r → Fin (n + 1) := fun i =>
    ⟨(flag i).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (flag i))⟩
  have hrank : StrictMono rank := fun _ _ h => Finset.card_lt_card (hf h)
  simpa using Fintype.card_le_of_injective rank hrank.injective

/-- Every allowed length is achieved by a sequence of initial segments. -/
theorem exists_flag_iff (r n : ℕ) :
    (∃ flag : Fin r → Finset (Fin n), StrictMono flag) ↔ r ≤ n + 1 := by
  constructor
  · rintro ⟨_, hf⟩
    exact flag_length_le hf
  · intro h
    let flag := fun i : Fin r => Finset.univ.filter fun x : Fin n => x.val < i.val
    refine ⟨flag, ?_⟩
    intro i j hij
    have hlt : i.val < j.val := hij
    apply lt_of_le_not_ge
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ((Finset.mem_filter.mp hx).2).trans hlt⟩
    · intro sub
      let x : Fin n := ⟨i.val, by omega⟩
      have hx : x ∈ flag j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact (lt_irrefl i.val) (Finset.mem_filter.mp (sub hx)).2

/-- Beyond the admissible range the empty family covers all targets vacuously. -/
theorem coverSize_eq_zero_iff (r n : ℕ) : coverSize r n = 0 ↔ n + 1 < r := by
  constructor
  · intro hzero
    by_contra! h
    obtain ⟨flag, hf⟩ := (exists_flag_iff r n).mpr h
    obtain ⟨family, _, hits, card⟩ := (coverSize_isLeast r n).1
    obtain ⟨C, hC, _⟩ := hits flag hf
    exact (Finset.card_pos.mpr ⟨C, hC⟩).ne' (card.trans hzero)
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply (coverSize_isLeast r n).2
    refine ⟨∅, ?_, ?_, rfl⟩
    · simp
    · intro flag hf
      exact (h.not_ge (flag_length_le hf)).elim

#print axioms coverSize_isLeast
#print axioms flag_length_le
#print axioms exists_flag_iff
#print axioms coverSize_eq_zero_iff

end Review
