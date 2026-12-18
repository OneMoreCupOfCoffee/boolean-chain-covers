import CentralOwner

/-! The request sent to the finite designation law names the local
owner whose relabeled value is the prescribed component of the tile. -/
noncomputable section
namespace Dasef.Central
open Corner Gross Realization Chains

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Prepared r K n T ε} {t : Fin r → Fin K} {f : Family p t}
    {b : Piece f} {x : Word n r} {l : Fin r → ℕ}
    {hv : ∀ a, valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l}

theorem Locked.request (H : Locked f b x l hv)
    (a : Decode.State p.s.reg x t) (s : Index r K → Decode.Seed n) (j : Fin r) :
    let P := Decode.plan p.s.reg x t a
    let i := (j,t j)
    let B := band P t (Decode.width T K n) l (hv a) i
    let D := fun k => Decode.orientation p.s x t l hv a k (s k)
    let σ := Orient.orders P i p.s.table (Decode.seed p.s.reg x j)
    ∃ (hb : B = f.c.B b.1 j) (u : Fin B.count),
      (blocks P t (Decode.width T K n) l (hv a) D i).request = .current u ∧
      Fin.cast (congrArg Band.count hb) (B.relabel σ u) = b.2 j := by
  intro P i B D σ
  obtain ⟨hb,he⟩ := H a j
  refine ⟨hb,B.owner (D i) (selected P i),?_,he (s i)⟩
  simp [blocks,Band.block,i,B]

#print axioms Locked.request
end Dasef.Central
