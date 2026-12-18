import FiniteBounds

/- Coverage is unchanged by repeated cuts, for each individual family of
chains and for each family of permutations, precisely in the finite range. -/
namespace Review
open Dasef Finset
open scoped Classical

theorem strict_iff_weak {n r : ℕ} (hr : r ≤ n + 1)
    (F : Finset (Finset (Finset (Fin n)))) :
    (∀ f : Fin r → Finset (Fin n), StrictMono f →
      ∃ C ∈ F, ∀ i, f i ∈ C) ↔
    (∀ f : Fin r → Finset (Fin n), Monotone f →
      ∃ C ∈ F, ∀ i, f i ∈ C) := by
  refine ⟨fun h f hf => ?_, fun h f hf => h f hf.monotone⟩
  let A := univ.image f
  have hA : Balance.nested A := by
    intro X hx Y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact (le_total i j).imp (@hf i j) (@hf j i)
  -- The distinct sets of f belong to one chain with all n+1 ranks.
  obtain ⟨σ, incl⟩ := FlagLimit.extend A hA
  have large : n + 1 ≤ (Balance.prefixes σ).card := by
    let B (i : Fin (n + 1)) := Chains.initial σ.symm i.val
    have size (i : Fin (n + 1)) : (B i).card = i.val :=
      Chains.initial_card σ.symm (Nat.le_of_lt_succ i.isLt)
    have inclB : univ.image B ⊆ Balance.prefixes σ := by
      intro Y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      apply (FlagLimit.in_prefixes σ _).mpr
      intro u
      rw [size]
      simp [B, Chains.initial]
    have inj : Function.Injective B := by
      intro i j he
      exact Fin.ext ((size i).symm.trans ((congrArg Finset.card he).trans (size j)))
    simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
      using card_le_card inclB
  have small : A.card ≤ r := card_image_le.trans_eq (by simp)
  -- Pad to exactly r distinct ranks. Coverage of these gives the original witness.
  obtain ⟨P, hAP, hP, len⟩ :=
    exists_subsuperset_card_eq incl small (hr.trans large)
  have nested : Balance.nested P := fun X hx Y hy =>
    Balance.prefixes_nested σ X (hP hx) Y (hP hy)
  obtain ⟨C, hc, sub⟩ := (coverage_iff F).mp h P len nested
  exact ⟨C, hc, fun i => sub (hAP (mem_image_of_mem f (mem_univ i)))⟩

theorem strict_iff_words {n r : ℕ} (hr : r ≤ n + 1) (P : Central.Perms n) :
    FlagLimit.Covers false r P ↔
      ∀ x : Corner.Word n r, ∃ σ ∈ P, Prefix.covers σ x := by
  constructor
  · intro h x
    have weak : Monotone (Balance.flag x) := by
      intro i j hij u hu
      exact (Balance.mem_flag x j u).mpr (((Balance.mem_flag x i u).mp hu).trans hij)
    obtain ⟨C, hc, sub⟩ := (strict_iff_weak hr _).mp
      (FlagLimit.to_chains h).1.2 (Balance.flag x) weak
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hc
    refine ⟨σ, hσ, fun i u => ?_⟩
    have cut := (FlagLimit.in_prefixes σ _).mp (sub i) u
    rwa [Balance.mem_flag, Balance.card_flag] at cut
  · exact fun h f hf _ => Balance.flags_of_words f P h hf.monotone

/-- The empty family separates the two requirements beyond the range. -/
theorem coverage_range (r n : ℕ) :
    (∀ P : Central.Perms n, FlagLimit.Covers false r P ↔
      ∀ x : Corner.Word n r, ∃ σ ∈ P, Prefix.covers σ x) ↔ r ≤ n + 1 := by
  refine ⟨fun h => ?_, fun hr P => strict_iff_words hr P⟩
  by_contra hbad
  have vacuous : FlagLimit.Covers false r (∅ : Central.Perms n) :=
    fun _ hf _ => (hbad (flag_length_le hf)).elim
  obtain ⟨σ, hσ, _⟩ := (h ∅).mp vacuous (fun _ => 0)
  exact notMem_empty σ hσ

#print axioms strict_iff_weak
#print axioms strict_iff_words
#print axioms coverage_range
end Review
