import JointAlignmentUnique
import JointGate

/-! On a designated representative the observed block and seed in
the global schedule are those of the whole physical tile. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner
variable {n r K : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Gross.Prepared r K n T ε} (F : ∀ t, Central.Family p t) (c : Setoid (Fin r))

theorem aligned (a : Central.Tile F) (x : Word n r) (hx : Central.member F a x)
    (l : Fin r → ℕ) (hr : ∀ j, Fibre.initial (Layers.tally x) j = Central.origin p a.1 j + l j)
    (o : Outcome p c) (he : designate p c x a.1 l o) :
    tileHit F (plan p.s.reg c o.1 o.2.1) o.1.1.1.2 (Shared.trajectory c o.1) o.2.2 a := by
  refine ⟨?_,?_,x,hx,l,hr,he.2⟩
  · obtain ⟨u,hu,_⟩ := hx
    have hd : Decode.rule p.s.reg x = (F a.1).c.d.block a.2.1 := by
      rw [← hu]
      exact Central.decoded (F a.1) a.2.1 u
    intro j
    rw [← hd]
    have hb := congrArg Prod.fst (he.1.2 j).symm
    exact Prod.ext hb rfl
  · obtain ⟨u,hu,_⟩ := hx
    intro j
    have hs := congrArg Prod.snd (he.1.2 j).symm
    exact hs.trans
      (congrFun (Central.owner_seed (F a.1) a.2 x u hu) j)

#print axioms aligned
end Dasef.Joint
