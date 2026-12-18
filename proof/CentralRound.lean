import CentralAssemble
import PartitionPrice
import BalanceEncode
import BalancePermutation

/-! Combine actual finite covers. Existence of the exterior cover and
the prescribed partition covers is explicitly left as an input. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical Dasef.Partition
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

variable (F : ∀ t, Family p t)

abbrev Perms (n : ℕ) := Finset (Equiv.Perm (Fin n))

def CoverAt (δ : ℝ) (c : Setoid (Fin r)) : Prop :=
  ∃ Q : Perms n, (Q.card:ℝ) ≤
      (1+δ) * p.s.M * Partition.price (buckets K) K c / (1-δ) ∧
    ∀ b, live F b → Setoid.ker (tuple F b) = c →
      ∃ π ∈ Q, ∀ x, member F b x → Prefix.covers π x

def Outside (p : Prepared r K n T ε) (δ : ℝ) : Prop :=
  ∃ E : Perms n, (E.card:ℝ) ≤ δ * p.s.M ∧
    ∀ x, ¬ GridWord p x → hits E x

theorem merge {δ : ℝ} (hs : ∀ c, CoverAt F δ c) :
    ∃ Q : Perms n, (Q.card:ℝ) ≤
        ∑ c : Setoid (Fin r), (1+δ)*p.s.M*Partition.price (buckets K) K c/(1-δ) ∧
      serves F Q := by
  unfold CoverAt at hs
  choose Q hQ h using hs
  refine ⟨univ.biUnion Q,?_,?_⟩
  · have hc : ((univ.biUnion Q).card:ℝ) ≤ ∑ c, ((Q c).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=univ) (t:=Q))
    exact hc.trans (sum_le_sum fun c _ => hQ c)
  intro b hb
  obtain ⟨π,hπ,hw⟩ := h _ b hb rfl
  exact ⟨π,mem_biUnion.mpr ⟨_,mem_univ _,hπ⟩,hw⟩

def Target (r n : ℕ) (γ : ℝ) : Prop :=
  ∃ A : Perms n, Balance.coefficient r n ≤ A.card ∧
    (A.card:ℝ) ≤ (1+γ)*Balance.coefficient r n ∧
    (∀ x : Word n r, hits A x) ∧
    ∀ f : Fin r → Finset (Fin n), Monotone f →
      ∃ π ∈ A, ∀ i u, u ∈ f i ↔ (π u).val < (f i).card

theorem finish [NeZero K] {δ γ : ℝ} {P : Perms n} (h : Certificate F δ P)
    (hout : Outside p δ) (hc : ∀ c, CoverAt F δ c)
    (hb : δ*p.s.M + δ*p.s.M +
      (∑ c : Setoid (Fin r), (1+δ)*p.s.M*Partition.price (buckets K) K c/(1-δ)) ≤
        (1+γ)*p.s.M) :
    Target r n γ := by
  obtain ⟨E,hE,he⟩ := hout
  obtain ⟨Q,hQ,hq⟩ := merge F hc
  obtain ⟨_,ha⟩ := combine F h.extra hq
  have hall (x : Word n r) : hits (E ∪ (P ∪ Q)) x := by
    by_cases hx : GridWord p x
    · obtain ⟨π,hπ,hw⟩ := ha x hx
      exact ⟨π,mem_union_right _ hπ,hw⟩
    obtain ⟨π,hπ,hw⟩ := he x hx
    exact ⟨π,mem_union_left _ hπ,hw⟩
  refine ⟨_,Balance.word_lower _ hall,?_,hall,fun f => Balance.flags_of_words f _ hall⟩
  rw [← h.balance]
  have hn : ((E ∪ (P ∪ Q)).card:ℝ) ≤ (E.card:ℝ) + (P.card + (Q.card:ℝ)) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le P Q) _)
  have hp := h.small
  rw [← h.balance] at hp
  rw [← add_assoc] at hn
  exact (hn.trans (add_le_add (add_le_add hE hp) hQ)).trans hb

#print axioms merge
#print axioms finish
end Dasef.Central
