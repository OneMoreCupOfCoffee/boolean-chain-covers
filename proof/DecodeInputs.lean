import DecodeHistory
import StampSetup

/-! The same setup, word, schedule and seed choice supply the
denominator, stock of marker residues and endpoint tests. -/
noncomputable section
namespace Dasef.Decode
open Finset Corner Layout Words Realization
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] {T ε : ℝ}
  (d : Stamp.Setup r K n T ε (Alphabet r K n)) (x : Word n r) (t : Fin r → Fin K)

abbrev width (T : ℝ) (K n : ℕ) := Corner.length T K n - 1

abbrev orientation (l : Fin r → ℕ)
    (h : ∀ a, valid (plan d.reg x t a) t (width T K n) l)
    (a : State d.reg x t) :=
  Orient.oriented (plan d.reg x t a) t (width T K n) l (h a)
    (Orient.orders (plan d.reg x t a)) (seed d.reg x) d.table

theorem endpoint (hx : x ∉ d.bad) (l : Fin r → ℕ) (hl : ∀ j, l j ≤ width T K n)
    (h : ∀ a, valid (plan d.reg x t a) t (width T K n) l)
    (a : State d.reg x t) (i : Index r K) :
    1 - SeedDecay.deficit n ≤ ∑ z : Seed n, Selection.uniform z *
      (den (plan d.reg x t a) t (width T K n) l (h a) i *
        (seeded (plan d.reg x t a) t (width T K n) l (h a)
          (orientation d x t l h a) i z).factor) :=
  Roster.endpoint (plan d.reg x t a) t l hl (h a) (d.tested x hx) (seed d.reg x) i

theorem stock (hx : Stock.Regular d.reg x) (a : State d.reg x t) (s : Index r K → Seed n) :
    enough (plan d.reg x t a) t (history d.reg x t a s) ∧
    ∀ z, let m := marks (plan d.reg x t a) t (history d.reg x t a s) z
      ∀ j < m.u, Stock.rate r n * ((m.b + m.u - j : ℕ) : ℝ) ≤ ((m.a - j : ℕ) : ℝ) :=
  d.stock x hx (plan d.reg x t a) rfl rfl t (history d.reg x t a s)

theorem fibre_bound [NeZero K] (a : State d.reg x t) (s : Index r K → Seed n) :
    ((fibre (plan d.reg x t a) (history d.reg x t a s) (Fibre.initial d.start)).card : ℝ) ≤
      Stamp.upper r K n * Nat.multinomial univ d.start /
        ((↑(Fintype.card (Corner.Group K) * r.factorial * Fintype.card (Seed n)) : ℝ)^r) := by
  have he : Fintype.card (Corner.Group K) * r.factorial * Fintype.card (Seed n) =
      Stamp.modulus r K n := by
    rw [Fintype.card_fin,Fintype.card_fin]
    rfl
  rw [he]
  exact (d.norm (plan d.reg x t a) rfl (history d.reg x t a s)).2.2

#print axioms endpoint
#print axioms stock
#print axioms fibre_bound
end Dasef.Decode
