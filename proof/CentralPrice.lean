import CentralTiles
import DecodePrepared

/-! The charge and the calibrated average are evaluated on the
same physical word and cell. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

variable [NeZero K]

def paid (p : Prepared r K n T ε) (t : Fin r → Fin K) (m : Letter r → ℕ)
    (x : Word n r) : Prop :=
  ∃ l : Fin r → ℕ, (∀ j, l j ≤ Decode.width T K n) ∧
    (∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j) ∧
    ∃ hv : ∀ a, Realization.valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l,
      Stamp.keep r K n * Retain.main r K (buckets K)
        (Fintype.card (Set.range (Decode.group p.s.reg x))) (Nat.multinomial univ m) ≤
        Decode.pay p.s x t l hv

theorem price (b : Piece f) (x : Word n r) (hl : 0 < length T K n)
    (hx : x ∉ exceptions p.s) (h : contains f b x) (hs : ¬ excluded f b.1) :
    paid p t (f.c.m (first r)) x := by
  obtain ⟨z,rfl,hz,_⟩ := h
  obtain ⟨l,hbound,hr⟩ := (band_iff f _ z).mp hz
  refine ⟨l,hbound,hr,?_⟩
  refine Decode.prepared p _ t l hx hbound ?_ (f.c.B b.1) (f.c.m (first r))
    (free f b.1 z) (lower f b.1 z l hr) (f.c.width b.1)
    (fun hb => hs ((same_test f b.1 z).mpr hb))
  intro j
  simpa only [origin,show Decode.width T K n + 1 = length T K n by
    unfold Decode.width; omega] using hr j

#print axioms price
end Dasef.Central
