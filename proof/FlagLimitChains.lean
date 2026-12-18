import FlagLimitPrefix

/-! The minimum number of arbitrary chains needed to cover every strict
r-term chain. Each covering chain is merely totally ordered by inclusion.
Endpoint sets are allowed. The entire flag must lie on one chosen chain. -/
noncomputable section
namespace Dasef.FlagLimit
open Finset Filter
open scoped Classical Topology

def ChainCovers (r : ℕ) {n : ℕ} (Q : Finset (Chain n)) : Prop :=
  (∀ C ∈ Q, Balance.nested C) ∧
    ∀ f : Fin r → Finset (Fin n), StrictMono f → ∃ C ∈ Q, ∀ i, f i ∈ C

variable {r n : ℕ}

theorem to_chains {P : Central.Perms n} (hP : Covers false r P) :
    ChainCovers r (P.image Balance.prefixes) ∧
      ∀ C ∈ P.image Balance.prefixes, Maximal C := by
  have hm (C : Chain n) (hC : C ∈ P.image Balance.prefixes) : Maximal C := by
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hC
    exact maximal σ
  refine ⟨⟨fun C hC => (hm C hC).1,?_⟩,hm⟩
  intro f hf
  obtain ⟨σ,hσ,he⟩ := hP f hf (by simp)
  exact ⟨Balance.prefixes σ,mem_image_of_mem _ hσ,fun i => (in_prefixes σ _).mpr (he i)⟩

theorem to_perms {Q : Finset (Chain n)} (hQ : ChainCovers r Q) :
    ∃ P : Central.Perms n, Covers false r P ∧ P.card ≤ Q.card := by
  have he (C : ↥Q) := extend C.val (hQ.1 C.val C.property)
  let σ (C : ↥Q) := (he C).choose
  have hs (C : ↥Q) : C.val ⊆ Balance.prefixes (σ C) := (he C).choose_spec
  refine ⟨univ.image σ,?_,card_image_le.trans ?_⟩
  · intro f hf _
    obtain ⟨C,hC,hfC⟩ := hQ.2 f hf
    let c : ↥Q := ⟨C,hC⟩
    exact ⟨σ c,mem_image_of_mem _ (mem_univ c),fun i =>
      (in_prefixes (σ c) _).mp (hs c (hfC i))⟩
  · rw [card_univ,Fintype.card_coe]

theorem chains_possible (r n : ℕ) :
    ∃ m : ℕ, ∃ Q : Finset (Chain n), ChainCovers r Q ∧ Q.card = m := by
  obtain ⟨P,hP,_⟩ := attained false r n
  exact ⟨_,_,(to_chains hP).1,rfl⟩

def chainMinimum (r n : ℕ) : ℕ := Nat.find (chains_possible r n)

theorem chain_attained (r n : ℕ) :
    ∃ Q : Finset (Chain n), ChainCovers r Q ∧ Q.card = chainMinimum r n :=
  Nat.find_spec (chains_possible r n)

theorem chain_minimal {Q : Finset (Chain n)} (h : ChainCovers r Q) :
    chainMinimum r n ≤ Q.card :=
  Nat.find_min' (chains_possible r n) ⟨Q,h,rfl⟩

theorem chain_eq (r n : ℕ) : chainMinimum r n = strictMinimum r n := by
  apply le_antisymm
  · obtain ⟨P,hP,he⟩ := attained false r n
    exact ((chain_minimal (to_chains hP).1).trans card_image_le).trans_eq he
  obtain ⟨Q,hQ,he⟩ := chain_attained r n
  obtain ⟨P,hP,hc⟩ := to_perms hQ
  exact ((minimal hP).trans hc).trans_eq he

theorem optimal_maximal (r n : ℕ) :
    ∃ Q : Finset (Chain n), ChainCovers r Q ∧ Q.card = chainMinimum r n ∧
      ∀ C ∈ Q, Maximal C := by
  obtain ⟨P,hP,he⟩ := attained false r n
  obtain ⟨hq,hm⟩ := to_chains hP
  refine ⟨_,hq,le_antisymm ?_ (chain_minimal hq),hm⟩
  rw [chain_eq]
  exact card_image_le.trans_eq he

theorem chain_ratio (h : ∀ γ : ℝ, 0 < γ → ∀ᶠ n : ℕ in atTop, Central.Target r n γ) :
    Tendsto (fun n => (chainMinimum r n : ℝ) / Balance.coefficient r n) atTop (𝓝 1) := by
  simp only [chain_eq]
  exact strict_ratio h

#print axioms to_chains
#print axioms to_perms
#print axioms chains_possible
#print axioms chain_attained
#print axioms chain_minimal
#print axioms chain_eq
#print axioms optimal_maximal
#print axioms chain_ratio
end Dasef.FlagLimit
