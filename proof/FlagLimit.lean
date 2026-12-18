import CentralRound

/-! Extremal numbers for strict flags of r sets. A permutation sends a
site to its zero-based position, so its prefixes form a maximal chain.
We treat both the internal flags and the convention allowing endpoints. -/
noncomputable section
namespace Dasef.FlagLimit
open Filter Finset Corner
open scoped Classical Topology

/-- Requiring internal sets excludes both the empty and the full set.
One permutation must witness every cut of the flag simultaneously. -/
def Covers (internal : Bool) (r : ℕ) {n : ℕ} (P : Central.Perms n) : Prop :=
  ∀ f : Fin r → Finset (Fin n), StrictMono f →
    (internal = true → ∀ i, (f i).Nonempty ∧ f i ≠ univ) →
    ∃ σ ∈ P, ∀ i u, u ∈ f i ↔ (σ u).val < (f i).card

theorem possible (internal : Bool) (r n : ℕ) :
    ∃ m : ℕ, ∃ P : Central.Perms n, Covers internal r P ∧ P.card = m := by
  have hall (x : Word n r) : ∃ σ ∈ univ, Prefix.covers σ x := by
    obtain ⟨σ,hσ⟩ := Prefix.one_word x
    exact ⟨σ,mem_univ _,hσ⟩
  exact ⟨_,univ,(fun f hf _ => Balance.flags_of_words f univ hall hf.monotone),rfl⟩

def least (internal : Bool) (r n : ℕ) : ℕ := Nat.find (possible internal r n)

/-- Minimum for strict flags whose sets are all nonempty and proper. -/
def minimum (r n : ℕ) : ℕ := least true r n

/-- Minimum for all strict flags, permitting the endpoints. -/
def strictMinimum (r n : ℕ) : ℕ := least false r n

theorem attained (internal : Bool) (r n : ℕ) :
    ∃ P : Central.Perms n, Covers internal r P ∧ P.card = least internal r n :=
  Nat.find_spec (possible internal r n)

theorem minimal {internal : Bool} {r n : ℕ} {P : Central.Perms n}
    (h : Covers internal r P) : least internal r n ≤ P.card :=
  Nat.find_min' (possible internal r n) ⟨P,h,rfl⟩

theorem lower (internal : Bool) {r n : ℕ} (hn : r + 1 ≤ n) :
    Balance.coefficient r n ≤ least internal r n := by
  obtain ⟨P,hP,he⟩ := attained internal r n
  exact (Balance.permutation_lower hn P (fun f hf hi => hP f hf (fun _ => hi))).trans_eq he

theorem upper (internal : Bool) {r n : ℕ} {γ : ℝ} (h : Central.Target r n γ) :
    (least internal r n : ℝ) ≤ (1 + γ) * Balance.coefficient r n := by
  obtain ⟨P,_,hc,_,hp⟩ := h
  have hP : Covers internal r P := fun f hf _ => hp f hf.monotone
  exact (Nat.cast_le.mpr (minimal hP)).trans hc

variable {r : ℕ} (h : ∀ γ : ℝ, 0 < γ → ∀ᶠ n : ℕ in atTop, Central.Target r n γ)
include h

theorem both (internal : Bool) :
    Tendsto (fun n => (least internal r n : ℝ) / Balance.coefficient r n) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop (r+1),h (ε/2) (by positivity)] with n hn hg
  have hp := (Balance.maximum r n).1
  have hlo : 1 ≤ (least internal r n : ℝ) / Balance.coefficient r n :=
    (one_le_div hp).mpr (Nat.cast_le.mpr (lower internal hn))
  have hhi := (div_le_iff₀ hp).mpr (upper internal hg)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

theorem ratio :
    Tendsto (fun n => (minimum r n : ℝ) / Balance.coefficient r n) atTop (𝓝 1) :=
  both h true

theorem strict_ratio :
    Tendsto (fun n => (strictMinimum r n : ℝ) / Balance.coefficient r n) atTop (𝓝 1) :=
  both h false

#print axioms possible
#print axioms attained
#print axioms minimal
#print axioms lower
#print axioms upper
#print axioms both
#print axioms ratio
#print axioms strict_ratio
end Dasef.FlagLimit
