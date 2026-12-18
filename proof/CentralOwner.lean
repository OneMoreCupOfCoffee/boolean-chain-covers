import CentralOwnerInput

/-! The actual orientation in Decode.pay recovers the same tuple of
canonical current owner labels, for every state and every seed argument. -/
noncomputable section
namespace Dasef.Central
open Corner Gross Realization Chains
open scoped Classical

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)
  (b : Piece f) (x : Word n r)

/-- The local pivot indices can depend on the enumeration. The relabeled
owner in physical order is exactly the specified component of the tile. -/
def Locked (l : Fin r → ℕ)
    (hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l) : Prop :=
  ∀ (a : Decode.State p.s.reg x t) (j : Fin r),
    let P := Decode.plan p.s.reg x t a
    let i := (j,t j)
    let B := band P t (Decode.width T K n) l (hv a) i
    let σ := Orient.orders P i p.s.table (Decode.seed p.s.reg x j)
    ∃ hb : B = f.c.B b.1 j, ∀ s : Decode.Seed n,
      Fin.cast (congrArg Band.count hb)
        (B.relabel σ (B.owner (Decode.orientation p.s x t l hv a i s)
          (selected P i))) = b.2 j

theorem locked (h : contains f b x) (l : Fin r → ℕ) (hl : ∀ j, l j ≤ Decode.width T K n)
    (hr : ∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j)
    (hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l) :
    Locked f b x l hv := by
  obtain ⟨z,hz,_,hy⟩ := h
  have hlabel : Canon.frameLabel f.c.d b.1 z (Decode.seed p.s.reg x) p.s.table = b.2 := by
    rw [owner_seed f b x z hz]
    exact hy
  intro a j
  have hb := ReserveBand.agrees _ _ _ _ _ (owner_fit f b x z hz l hr a) (hv a) j
  refine ⟨hb,fun s => ?_⟩
  exact (Canon.same_owner (owner_aligned f b x z hz a) (hv a) hl
    (Decode.seed p.s.reg x) p.s.table j s hb).trans (congrFun hlabel j)

theorem owns (h : contains f b x) (hx : x ∉ Gross.exceptions p.s)
    (l : Fin r → ℕ) (hl : ∀ j, l j ≤ Decode.width T K n)
    (hr : ∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j) :
    Locked f b x l (Decode.feasible p x t l hx hl) :=
  locked f b x h l hl hr _

#print axioms locked
#print axioms owns
end Dasef.Central
