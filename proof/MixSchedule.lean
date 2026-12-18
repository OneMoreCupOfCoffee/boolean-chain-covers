import MixMasked
import MixWeights

/-! The full schedule average of the earlier product at the physical target.
All slots, including empty and future-only ones, participate in the draw. -/

noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction Packing Projection Realization Words
open scoped Classical

attribute [local instance] activeFinite moveFinite

variable {r K : ℕ} {C G A Ω S : Type} [Fintype C] [Fintype G] [DecidableEq G]
  [Fintype Ω] [Fintype S] [DecidableEq S]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)
  (region : Ω → Region r A G (Fin r)) (target : Ω → Letter r)
  (rest : Fin r → Equiv.Perm (Fin r) × S)

def earlierTest (fixed : Fin r → Equiv.Perm (Fin r)) (w : ℕ) (u : Table cls hc K)
    (free : Free pinned cls hc t) : ℝ :=
  mean (fun v : Index r K → Equiv.Perm (Fin r) =>
    earlierProduct (plan cls (extend cls hc u) (now cls hc t) hc
      (keep t fixed v) region target pinned free) t w)

def raw (w : ℕ) : ℝ :=
  ∑ d, weights (Pinned.Free pinned) (Fin r) (actual cls hc t)
      (uniformWeight (Active cls hc t)) d *
      ∏ b, Ratios.factor (cellCounts region target pinned b)
        (Ratios.operation C (M := actual cls hc t)
          (op cls (synced cls hc t) (now cls hc t) t w) d b)

theorem conditioned (fixed : Fin r → Equiv.Perm (Fin r)) (w : ℕ) :
    mean (fun p : Active cls hc t =>
      mean (earlierTest cls hc t pinned region target fixed w p.val)) =
        raw cls hc t pinned region target w := by
  rw [uniform_mean]
  exact joint_average cls (synced cls hc t) (now cls hc t) t hc region target pinned
    (aligned cls hc t) w fixed (uniformWeight (Active cls hc t))

theorem schedule (w : ℕ) :
    mean (masked pinned rest cls hc t
      (earlierTest cls hc t pinned region target (fun j => (rest j).1) w)) =
    price C G (Equiv.Perm (Fin r) × S) r K *
      raw cls hc t pinned region target w := by
  rw [full_average, conditioned]

theorem agreement (hB : r*K ≤ Fintype.card G) :
    mean (masked pinned rest cls hc t (fun _ _ => 1)) =
      price C G (Equiv.Perm (Fin r) × S) r K := by
  have ha : Nonempty (Active cls hc t) := exists_active cls hc t
  have hf : Nonempty (Free pinned cls hc t) := room cls hc t pinned hB
  have one (X : Type) [Fintype X] (h : Nonempty X) :
      mean (fun _ : X => 1) = 1 := by
    rw [uniform_mean]
    simpa only [mul_one] using uniform_total h
  rw [full_average,one _ hf,one _ ha,mul_one]

theorem marker_price (C G S : Type) [Fintype C] [Fintype G] [Fintype S] [Nonempty G]
    (r K : ℕ) :
    let m := Fintype.card G * r.factorial * Fintype.card S
    price C G (Equiv.Perm (Fin r) × S) r K =
      (1 / (K : ℝ)) ^ (r - Fintype.card C) *
        (1 / ((Fintype.card G).descFactorial (Fintype.card C) : ℝ) *
          ((Fintype.card G : ℝ) / m) ^ r) := by
  intro m
  have h : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hm : (Fintype.card G : ℝ) / m =
      1 / (Fintype.card (Equiv.Perm (Fin r) × S) : ℝ) := by
    unfold m
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Nat.mul_assoc,
       Nat.cast_mul,← div_div,div_self h]
  rw [hm]
  rfl

#print axioms conditioned
#print axioms schedule
#print axioms agreement
#print axioms marker_price
end Dasef.Mix
