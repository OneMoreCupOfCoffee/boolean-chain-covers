import CentralTiles

/-! The abstract envelope charge is the exact number of physical
chain tuples rejected by the two tests. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross Envelope
open scoped Classical
attribute [local instance] Cell.finite

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  {p : Prepared r K n T ε} {t : Fin r → Fin K} (f : Family p t)

theorem labels_card (a : f.c.X) : (Fintype.card (Labels f a):ℝ) = tiles (f.c.B a) := by
  simp [Labels,Fintype.card_pi,tiles,Nat.cast_prod]

variable (F : ∀ t, Family p t)

def reject (b : Tile F) := excluded (F b.1) b.2.1

def charged := univ.filter (reject F)

theorem charge_eq : ((charged F).card:ℝ) = ∑ t, Envelope.charge (F t).c p.s.start := by
  rw [charged,natCast_card_filter,Fintype.sum_sigma]
  refine sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_sigma,Envelope.charge,Corner.bill]
  refine sum_congr rfl ?_
  intro a _
  split
  · rename_i h
    calc
      _ = ∑ _ : Labels (F i) a, (1:ℝ) := by
        refine sum_congr rfl fun y _ => ?_
        apply ite_eq_left
        exact h
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one,labels_card]
  · rename_i h
    refine sum_eq_zero fun y _ => ?_
    apply ite_eq_right
    exact h

theorem budget : ((exceptions p.s).card:ℝ) + ((charged F).card:ℝ) ≤ 3*ε*p.s.M := by
  have hh := p.grid.2 p.s.reg p.s.pool_size p.s.M p.s.pos (fun t => (F t).c) p.s.start p.s.base
  rw [← charge_eq F] at hh
  have hk : (1:ℝ) ≤ K := by exact_mod_cast p.large.hk
  have hc := (le_mul_of_one_le_left (show 0 ≤ ((charged F).card:ℝ) from Nat.cast_nonneg _)
    (one_le_pow₀ (n:=2) hk)).trans hh
  linarith [p.small]

#print axioms labels_card
#print axioms charge_eq
#print axioms budget
end Dasef.Central
