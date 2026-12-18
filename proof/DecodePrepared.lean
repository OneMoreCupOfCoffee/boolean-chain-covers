import DecodeRetain
import DecodeFits
import GrossReady

/-! Apply the retained comparison to a prepared layout, an observed word
outside the global exception set and the counts of its current bands. -/
noncomputable section
namespace Dasef.Decode
open Finset Corner Layout Words Realization
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] {T ε : ℝ}
  (p : Gross.Prepared r K n T ε) (x : Word n r) (t : Fin r → Fin K) (l : Fin r → ℕ)

theorem feasible (hx : x ∉ Gross.exceptions p.s) (hl : ∀ j, l j ≤ width T K n)
    (a : State p.s.reg x t) : valid (plan p.s.reg x t a) t (width T K n) l := by
  obtain ⟨hv,_⟩ := Safe.plan (plan p.s.reg x t a) p.ready p.s.pool_size
    (Gross.regular p x hx).2.2 t l hl
  exact hv

set_option maxHeartbeats 800000 in
theorem prepared [NeZero K] (hx : x ∉ Gross.exceptions p.s) (hl : ∀ j, l j ≤ width T K n)
    (hr : ∀ j, Fibre.initial (Layers.tally x) j =
      Fibre.initial p.s.start j + (t j).val * (width T K n+1) + l j)
    (B : Fin r → Chains.Band) (m : Letter r → ℕ)
    (hf : ∀ j, (B j).f = Safe.observed p.s.reg x (rule p.s.reg x j) (left j) +
      Safe.observed p.s.reg x (rule p.s.reg x j) (right j))
    (hk : ∀ j, (B j).k + l j = Safe.observed p.s.reg x (rule p.s.reg x j) (left j))
    (hw : ∀ j, (B j).w = width T K n)
    (ht : ¬ (likelihood p.s.reg t (width T K n) (group p.s.reg x) x <
        Envelope.threshold K p.s.start m ∨
        (1+theta K)*Corner.words B (Corner.first r) < Corner.tiles B)) :
    ∃ hv : ∀ a, valid (plan p.s.reg x t a) t (width T K n) l,
      Stamp.keep r K n * Retain.main r K (buckets K)
        (Fintype.card (Set.range (group p.s.reg x))) (Nat.multinomial univ m) ≤
        pay p.s x t l hv := by
  let : Nonempty (Corner.Group K) := ⟨⟨0,Speed.bucket_pos p.large⟩⟩
  let : Nonempty (Seed n) := ⟨⟨0,p.seed⟩⟩
  have hroot : 0 < root K := zero_lt_one.trans_le p.large.ht
  have hθ : 0 ≤ theta K := div_nonneg zero_le_one hroot.le
  have hθ1 : theta K ≤ 1 := (div_le_one hroot).mpr p.large.ht
  obtain ⟨he,hs,_⟩ := Gross.regular p x hx
  let hv := feasible p x t l hx hl
  exact ⟨hv,retain p.s x t l hv p.large.hB he hs hl hr p.rate0 p.rate1 p.deficit p.price
    hθ hθ1 B m (fits p.s.reg x t l _ B hf hk hw) ht⟩

#print axioms feasible
#print axioms prepared
end Dasef.Decode
