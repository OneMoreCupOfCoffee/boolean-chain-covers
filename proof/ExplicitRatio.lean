import RatioOne

/-! Read the theorem without any project-specific definitions in
its statement. The two extrema are attained for n ≥ r+1. -/
namespace Dasef.FlagLimit
open Finset Filter
open scoped Topology

theorem explicit_ratio (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ =>
      (↑(sInf {k : ℕ | ∃ Q : Finset (Finset (Finset (Fin n))),
        (∀ C ∈ Q, ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a) ∧
        (∀ f : Fin r → Finset (Fin n), StrictMono f →
          ∃ C ∈ Q, ∀ i, f i ∈ C) ∧ Q.card = k}) : ℝ) /
      ↑(sSup {k : ℕ | ∃ m : Fin (r+1) → ℕ,
        (∑ i, m i) = n ∧ (∀ i, 0 < i.val → i.val < r → 0 < m i) ∧
        Nat.multinomial univ m = k})) atTop (𝓝 1) := by
  refine (question_4_1 r hr).congr' ?_
  filter_upwards [eventually_ge_atTop (r+1)] with n hn
  rw [largest_eq r n hn]
  congr 2
  · symm
    apply IsLeast.csInf_eq
    constructor
    · obtain ⟨Q,hQ,he⟩ := chain_attained r n
      exact ⟨Q,hQ.1,hQ.2,he⟩
    · rintro k ⟨Q,hc,hf,rfl⟩
      exact chain_minimal (Q:=Q) ⟨hc,hf⟩
  · symm
    apply IsGreatest.csSup_eq
    obtain ⟨_,hmax,m,ht,he⟩ := Balance.maximum r n
    have hm : Nat.multinomial univ m = Balance.coefficient r n := by exact_mod_cast he
    constructor
    · exact ⟨m,ht,fun i _ _ => Balance.positive_parts m ht hm hn i,hm⟩
    · rintro k ⟨a,ha,_,rfl⟩
      exact_mod_cast hmax a ha

#print axioms explicit_ratio
end Dasef.FlagLimit
