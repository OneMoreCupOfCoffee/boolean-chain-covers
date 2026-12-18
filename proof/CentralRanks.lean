import CentralCell
import CentralFacts

/-! Read back all offsets, counts and the earlier likelihood from an
arbitrary word of one physical skeleton. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

abbrev Choice (a : f.c.X) := ∀ j, Finset (Fin (f.c.B a j).f)

variable (a : f.c.X) (z : Choice f a)

def InBand : Prop := ∀ j, (f.c.B a j).k ≤ (z j).card ∧
  (z j).card ≤ (f.c.B a j).k + (f.c.B a j).w

theorem entry (i : Fin r) :
    Fibre.initial (f.c.m (first r)) i = origin p t i := by
  rw [origin,p.s.base.2]
  simpa only [first,offset,Bool.false_eq_true,↓reduceIte,add_zero] using f.c.starts (first r) i

theorem band_iff : InBand f a z ↔ inside p t (f.c.d.fill a z) := by
  constructor
  · intro h
    refine ⟨fun i => (z i).card - (f.c.B a i).k,?_,?_⟩
    · intro i
      have he := (h i).2
      rw [f.c.width] at he
      dsimp only
      omega
    · intro i
      rw [Hull.fill_ranks, Pi.add_apply, ← entry f i, ← f.c.base a i]
      have := (h i).1
      dsimp only
      omega
  rintro ⟨l,hl,he⟩ i
  have h := he i
  rw [Hull.fill_ranks, Pi.add_apply, ← entry f i, ← f.c.base a i] at h
  rw [f.c.width]
  have := hl i
  omega

theorem decoded : Decode.rule p.s.reg (f.c.d.fill a z) = f.c.d.block a := by
  rw [← f.label]
  exact (f.c.L.stable _ (f.c.d.base a)
    (fun k hk => f.c.d.outside a z k (fun i => hk _))).trans (f.c.L.identifies a)

theorem groups :
    Decode.group p.s.reg (f.c.d.fill a z) = f.c.d.groups a := by
  funext i
  rw [← Decode.group_id,decoded]
  rfl

theorem free (i : Fin r) :
    (f.c.B a i).f =
      Safe.observed p.s.reg (f.c.d.fill a z) (Decode.rule p.s.reg (f.c.d.fill a z) i) (left i) +
      Safe.observed p.s.reg (f.c.d.fill a z) (Decode.rule p.s.reg (f.c.d.fill a z) i) (right i) := by
  rw [decoded,active_count f.c.d a z i]
  exact (pair_card (f.c.d.fill a z) i (pool p.s.reg (f.c.d.block a i))).symm

theorem lower (l : Fin r → ℕ)
    (hl : ∀ i, Fibre.initial (Layers.tally (f.c.d.fill a z)) i = origin p t i + l i)
    (i : Fin r) :
    (f.c.B a i).k + l i =
      Safe.observed p.s.reg (f.c.d.fill a z) (Decode.rule p.s.reg (f.c.d.fill a z) i) (left i) := by
  rw [decoded,← left_count p f.c.d a z i]
  have h := hl i
  rw [Hull.fill_ranks,Pi.add_apply, ← entry f i, ← f.c.base a i] at h
  omega

def excluded : Prop :=
  likelihood p.s.reg t (length T K n - 1) (f.c.d.groups a) (f.c.d.base a) <
    threshold K p.s.start (f.c.m (first r)) ∨
    (1+theta K)*words (f.c.B a) (first r) < tiles (f.c.B a)

theorem same_test : excluded f a ↔
    likelihood p.s.reg t (length T K n - 1)
      (Decode.group p.s.reg (f.c.d.fill a z)) (f.c.d.fill a z) <
      threshold K p.s.start (f.c.m (first r)) ∨
    (1+theta K)*words (f.c.B a) (first r) < tiles (f.c.B a) := by
  rw [groups,fixed]
  rfl

#print axioms entry
#print axioms band_iff
#print axioms decoded
#print axioms groups
#print axioms free
#print axioms lower
#print axioms same_test
end Dasef.Central
