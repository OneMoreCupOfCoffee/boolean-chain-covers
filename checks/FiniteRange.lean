import Question

/- The gap profile has r+1 parts, of which just the r−1 interior
parts must be positive. Check the exact finite range of the denominator
without using the proposed proof of the limiting statement. -/
namespace Review

def gapProfiles (r n : ℕ) : Set (Fin (r + 1) → ℕ) :=
  {g | (∑ j, g j) = n ∧ ∀ j, 0 < j.val → j.val < r → 0 < g j}

/-- For r = s+1, use one element per interior gap and place any
remaining elements in the first gap. -/
def sparseProfile (s n : ℕ) (j : Fin (s + 2)) : ℕ :=
  if j.val = 0 then n - s else if j.val < s + 1 then 1 else 0

theorem sparseProfile_mem {s n : ℕ} (h : s ≤ n) :
    sparseProfile s n ∈ gapProfiles (s + 1) n := by
  constructor
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp [sparseProfile, Nat.sub_add_cancel h]
  · intro j hj hk
    simp [sparseProfile, hj.ne', hk]

theorem gapProfiles_nonempty_iff {r n : ℕ} (hr : 0 < r) :
    (gapProfiles r n).Nonempty ↔ r ≤ n + 1 := by
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr).elim
  | succ s =>
    constructor
    · rintro ⟨g, ht, positive⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at ht
      have bound : (∑ _i : Fin s, 1 : ℕ) ≤ ∑ i : Fin s, g i.castSucc.succ := by
        apply Finset.sum_le_sum
        intro i _
        exact positive _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at bound
      omega
    · intro h
      exact ⟨_, sparseProfile_mem (Nat.le_of_succ_le_succ h)⟩

-- Use exactly the set of natural numbers in the supremum in Question.lean.
def layerValues (r n : ℕ) : Set ℕ :=
  {k | ∃ gaps : Fin (r + 1) → ℕ,
    (∑ j, gaps j) = n ∧
    (∀ j, 0 < j.val → j.val < r → 0 < gaps j) ∧
    Nat.multinomial Finset.univ gaps = k}

theorem layerValues_bound (r n : ℕ) : n.factorial ∈ upperBounds (layerValues r n) := by
  rintro k ⟨g, ht, _, rfl⟩
  rw [Nat.multinomial, ht]
  exact Nat.div_le_self _ _

theorem largestLayer_max {r n : ℕ} (hr : 0 < r) (h : r ≤ n + 1) :
    IsGreatest (layerValues r n) (largestLayer r n) := by
  obtain ⟨g, ht, hp⟩ := (gapProfiles_nonempty_iff hr).mpr h
  have ne : (layerValues r n).Nonempty := ⟨_, g, ht, hp, rfl⟩
  have bd : BddAbove (layerValues r n) := ⟨_, layerValues_bound r n⟩
  exact ⟨Nat.sSup_mem ne bd, fun _ hk => le_csSup bd hk⟩

theorem largestLayer_positive {r n : ℕ} (hr : 0 < r) (h : r ≤ n + 1) :
    0 < largestLayer r n := by
  obtain ⟨g, _, _, he⟩ := (largestLayer_max hr h).1
  rw [← he]
  exact Nat.multinomial_pos _ _

theorem largestLayer_outside {r n : ℕ} (h : n + 1 < r) :
    largestLayer r n = 0 := by
  have impossible := mt (gapProfiles_nonempty_iff (show 0 < r by omega)).mp h.not_ge
  have empty : layerValues r n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨g, ht, hp, _⟩
    exact impossible ⟨g, ht, hp⟩
  change sSup (layerValues r n) = 0
  rw [empty]
  simp

theorem largestLayer_boundary (n : ℕ) : largestLayer (n + 1) n = n.factorial := by
  have top := largestLayer_max (Nat.succ_pos n) (le_refl (n + 1))
  apply le_antisymm (layerValues_bound _ _ top.1)
  apply top.2
  obtain ⟨ht, hp⟩ := sparseProfile_mem (le_refl n)
  refine ⟨_, ht, hp, ?_⟩
  have unit (j : Fin (n + 2)) : (sparseProfile n n j).factorial = 1 := by
    unfold sparseProfile
    split_ifs <;> simp
  rw [Nat.multinomial, ht, Finset.prod_eq_one (fun j _ => unit j), Nat.div_one]

#print axioms sparseProfile_mem
#print axioms gapProfiles_nonempty_iff
#print axioms layerValues_bound
#print axioms largestLayer_max
#print axioms largestLayer_positive
#print axioms largestLayer_outside
#print axioms largestLayer_boundary

end Review
