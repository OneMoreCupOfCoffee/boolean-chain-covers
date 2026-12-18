import CentralFloor
import CentralCover

/-! Use a tile's actual group equality relation. Any regular member
can serve as its witness. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

variable (F : ∀ t, Family p t)

def tuple (b : Tile F) := (F b.1).c.d.groups b.2.1

def degree (b : Tile F) := Fintype.card (Set.range (tuple F b))

theorem actual (b : Tile F) (x : Word n r) (hx : member F b x) :
    Decode.group p.s.reg x = tuple F b := by
  obtain ⟨z,rfl,_⟩ := hx
  exact groups (F b.1) _ z

theorem witness (hl : 0 < length T K n) :
    ∃ pick : {b // live F b} ↪ Word n r, ∀ b,
      member F b.val (pick b) ∧ pick b ∉ exceptions p.s := by
  choose pick hw using fun b : {b // live F b} => b.property.2
  have hi : Function.Injective pick := by
    intro b c h
    apply Subtype.ext
    exact apart F hl (pick c) (h ▸ (hw b).1) (hw c).1
  exact ⟨⟨pick,hi⟩,hw⟩

variable [NeZero K]

theorem retained {δ : ℝ} (hd : δ ≤ 1) (he : ε ≤ δ) (hl : 0 < length T K n)
    (b : Tile F) (hb : live F b) (x : Word n r)
    (hx : member F b x) (hg : x ∉ exceptions p.s) :
    ∃ l : Fin r → ℕ, (∀ j, l j ≤ Decode.width T K n) ∧
      (∀ j, Fibre.initial (Layers.tally x) j = origin p b.1 j + l j) ∧
      ∃ hv : ∀ a, Realization.valid (Decode.plan p.s.reg x b.1 a) b.1 (Decode.width T K n) l,
        bound r K n (degree F b) δ ≤ Decode.pay p.s x b.1 l hv := by
  have h : degree F b = classes p x := by unfold degree classes; rw [actual F b x hx]
  rw [h]
  exact uniform (F b.1) hd he b.2 x hl hg hx hb.1

#print axioms actual
#print axioms witness
#print axioms retained
end Dasef.Central
