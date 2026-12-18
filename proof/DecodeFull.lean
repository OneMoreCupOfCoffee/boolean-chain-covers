import DecodeLaw
import DecodeRetain

/-! An unconditioned finite schedule sum for the price of one
observed target. The partition and cell are held fixed in this identity. -/
noncomputable section
namespace Dasef.Decode
open Finset Layout Realization PhysicalAverage Restriction
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite

section Joint
variable {r K : ℕ} {C G S : Type} [Fintype C] [Fintype G] [DecidableEq G]
  [Fintype S] [DecidableEq S]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)
  (pinned : C ↪ G) (rest : Fin r → Equiv.Perm (Fin r) × S)

def full (F : Mix.State cls hc t pinned → Seeds r K S → ℝ) :=
  mean (masked cls hc t pinned rest F)

theorem full_sum (F : Mix.State cls hc t pinned → Seeds r K S → ℝ) :
    full cls hc t pinned rest F =
      ∑ z, Mix.uniformWeight (Draw cls hc t G S) z * masked cls hc t pinned rest F z :=
  Mix.uniform_mean _

theorem full_test (F : Mix.State cls hc t pinned → Seeds r K S → ℝ) :
    full cls hc t pinned rest F =
      Mix.price C G (Equiv.Perm (Fin r) × S) r K *
        ∑ a, Mix.uniformWeight (Mix.State cls hc t pinned) a *
          ∑ s, Average.weight (fun _ => Selection.uniform) s * F a s :=
  masked_sum cls hc t pinned rest F

end Joint

open Corner Words
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
  (d : Stamp.Setup r K n T ε (Alphabet r K n)) (x : Word n r) (t : Fin r → Fin K)
  (l : Fin r → ℕ) (h : ∀ a, valid (plan d.reg x t a) t (width T K n) l)

def rest (reg : LayoutMap n r K (Alphabet r K n)) (u : Word n r) (j : Fin r) :=
  (perm reg u j,seed reg u j)

def sample (a : State d.reg x t) (s : Seeds r K (Seed n)) :=
  Dasef.Path.sample (atlas (plan d.reg x t a) t (width T K n) l (h a)
    (fun i => orientation d x t l h a i (s i)) (history d.reg x t a s))
    (history d.reg x t a s) t x
    (fibre (plan d.reg x t a) (history d.reg x t a s) (Fibre.initial d.start))

set_option maxHeartbeats 600000 in
theorem full_pay :
    pay d x t l h =
      full (classes (group d.reg x)) (onto (group d.reg x)) t (ids (group d.reg x))
        (rest d.reg x) (sample d x t l h) :=
  (full_test (classes (group d.reg x)) (onto (group d.reg x)) t (ids (group d.reg x))
    (rest d.reg x) (sample d x t l h)).symm

#print axioms full_sum
#print axioms full_test
#print axioms full_pay
end Dasef.Decode
