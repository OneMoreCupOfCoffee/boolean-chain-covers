import JointPairs
import JointPrice
import JointQuery
import JointContract
import JointMarkCentral

/-! A normalized law over whole collections of tiles, with one
permutation per outcome and a uniform bound for all distinct pairs. -/
noncomputable section
namespace Dasef.Joint
open Finset Words Corner Gross
open scoped Classical
attribute [local instance] Envelope.Cell.finite
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    {p : Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

open Filter

def budget (p : Prepared r K n T ε) (c : Setoid (Fin r)) (δ : ℝ) :=
  p.s.M * Partition.price (buckets K) K c / (1-δ)

def Pack (δ : ℝ) : Prop :=
  ∃ Q : Queries F c, ∃ ν : Trial F c → ℝ,
    Fractional (K ^ Partition.degree c) (budget p c δ) (coefficient r K n) ν (chosen F c Q) ∧
    ∀ w, ∃ π, ∀ v : Node F c, chosen F c Q w v →
      ∀ x, Central.member F v.val x → Prefix.covers π x

set_option maxHeartbeats 900000 in
theorem pack {δ : ℝ} {P : Central.Perms n} (hd : δ < 1) (hp : stock p)
    (h : Central.Estimate F δ P) : Pack F c δ := by
  obtain ⟨Q,hQ⟩ := queries F c h
  obtain ⟨hD,he⟩ := price p c hd h.balance
  have hi (v : Node F c) : 1 / budget p c δ ≤ prob p c (fun o => incident F c Q o v) :=
    he.symm.trans_le (hQ v)
  obtain ⟨ν,hn,ht,hm,hp'⟩ :=
    equalize F c Q hp h.width _ (one_div_pos.mpr hD).le hi
  exact ⟨Q,ν,⟨hD,hn,ht,chosen_cap F c Q h.width,hm,hp'⟩,chosen_order F c Q⟩

theorem simultaneous {r : ℕ} {δ T : ℝ} (hr : 0 < r) (hT : 0 < T) (hδ : 0 < δ) (hd : δ < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ k : NeZero K, ∃ h : NeZero (Stamp.modulus r K n),
        letI := k; letI := h
        ∃ p : Prepared r K n T (δ/3), ∃ F : ∀ t, Central.Family p t, ∃ P,
          Central.Estimate F δ P ∧ ∀ c, Pack F c δ := by
  filter_upwards [with_stock hr hT hδ hd.le] with K hK
  filter_upwards [hK] with n hn
  obtain ⟨k,h,p,F,P,hp,hP⟩ := hn
  exact ⟨k,h,p,F,P,hP,fun c => pack F c hd hp hP⟩

#print axioms pack
#print axioms simultaneous
end Dasef.Joint
