import Decode
import DecodeInputs

/-! Price a retained target using the same physical word to choose
the partition, blocks, fixed permutations and orientation seeds. -/
noncomputable section
namespace Dasef.Decode
open Finset Corner Layout Words Realization
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite

def account {Ω C G A S : Type} {r K : ℕ}
    [Fintype C] [Fintype G] [DecidableEq G] [Fintype Ω]
    [AddCommGroup A] [Fintype A] [DecidableEq A] [NeZero K] [Fintype S]
    (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K) (pinned : C ↪ G)
    (region : Ω → Region r A G (Fin r)) (observed : Ω → Letter r)
    (fixed : Fin r → Equiv.Perm (Fin r)) (w : ℕ) (l base : Fin r → ℕ)
    (h : ∀ a, valid (Mix.plans cls hc t pinned region observed fixed a) t w l)
    (D : ∀ a i, S → Chains.SCD (band (Mix.plans cls hc t pinned region observed fixed a) t w l (h a) i).cube)
    (H : Mix.State cls hc t pinned → PhysicalAverage.Seeds r K S → Fin r → Fin K → A)
    (weights : Mix.State cls hc t pinned → Index r K → S → ℝ) :=
  Mix.price C G (Equiv.Perm (Fin r) × S) r K *
    ∑ a, Mix.uniformWeight (Mix.State cls hc t pinned) a *
      ∑ s, Average.weight (weights a) s *
        Dasef.Path.sample (atlas (Mix.plans cls hc t pinned region observed fixed a) t w l (h a)
          (fun i => D a i (s i)) (H a s)) (H a s) t observed
          (fibre (Mix.plans cls hc t pinned region observed fixed a) (H a s) base)

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
  (d : Stamp.Setup r K n T ε (Alphabet r K n)) (x : Word n r) (t : Fin r → Fin K)
  (l : Fin r → ℕ) (h : ∀ a, valid (plan d.reg x t a) t (width T K n) l)

def pay :=
  account (classes (group d.reg x)) (onto (group d.reg x)) t (ids (group d.reg x))
    d.reg x (perm d.reg x) (width T K n) l (Fibre.initial d.start) h (orientation d x t l h)
    (history d.reg x t) (fun _ _ => Selection.uniform)

variable [Nonempty (Corner.Group K)] [Nonempty (Seed n)]

set_option maxHeartbeats 600000 in
theorem retain (hB : r*K ≤ buckets K)
    (hx : x ∉ d.bad) (hs : Stock.Regular d.reg x)
    (hl : ∀ j, l j ≤ width T K n)
    (hr : ∀ j, Fibre.initial (Layers.tally x) j =
      Fibre.initial d.start j + (t j).val * (width T K n+1) + l j)
    (hρ : 0 ≤ Stock.rate r n) (hρ1 : Stock.rate r n ≤ 1)
    (hδ : SeedDecay.deficit n ≤ 1) (hκ : 0 < Stamp.upper r K n)
    (hθ : 0 ≤ theta K) (hθ1 : theta K ≤ 1)
    (B : Fin r → Chains.Band) (m : Letter r → ℕ)
    (hf : ∀ a, ReserveBand.Fits (plan d.reg x t a) t (width T K n) l B)
    (ht : ¬ (likelihood d.reg t (width T K n) (group d.reg x) x <
        Envelope.threshold K d.start m ∨
        (1+theta K)*Corner.words B (Corner.first r) < Corner.tiles B)) :
    Stamp.keep r K n * Retain.main r K (buckets K)
      (Fintype.card (Set.range (group d.reg x))) (Nat.multinomial univ m) ≤ pay d x t l h := by
  obtain ⟨b⟩ := nonempty d.reg x t hB
  have h₀ : (0:ℝ) < Nat.multinomial univ d.start :=
    Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hL : (0:ℝ) < Nat.multinomial univ m := Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hu (z : Seed n) : 0 ≤ Selection.uniform z := by unfold Selection.uniform; positivity
  have hcard : Fintype.card (Corner.Group K) = buckets K := Fintype.card_fin _
  rw [← hcard]
  exact Mix.retained (classes (group d.reg x)) (onto (group d.reg x)) t (ids (group d.reg x))
    d.reg x (perm d.reg x) (width T K n) l (Fibre.initial d.start) h (orientation d x t l h)
    (history d.reg x t) (observe d.reg x t _ l _ hr)
    (fun a s => (stock d x t hs a s).1) (fun _ _ => Selection.uniform)
    (fun _ _ => hu) hρ hρ1 hδ hθ hθ1 h₀ hL hκ (fibre_bound d x t)
    (fun a s => (stock d x t hs a s).2) (endpoint d x t hx l hl h)
    b B (ReserveBand.agrees _ _ _ _ B (hf b) (h b)) ht

#print axioms retain
end Dasef.Decode
