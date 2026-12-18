import SharedRename
import DecodeFull
import DecodeWeights
import GrossReady

/-! Disintegrate the price over a common, normalized space of schedules
for a partition. This space does not incorporate the subsequent path. -/
noncomputable section
namespace Dasef.Shared
open Finset Corner Gross Restriction Words
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] [NeZero K] {T ε : ℝ}
    (p : Prepared r K n T ε) (x : Word n r) (t : Fin r → Fin K)
    (l : Fin r → ℕ)
    (hv : ∀ a, Realization.valid (Decode.plan p.s.reg x t a) t (Decode.width T K n) l)

abbrev Universe (K n : ℕ) (c : Setoid (Fin r)) :=
  Space c K (Corner.Group K) (Decode.Seed n)

def view (g : Fin r → Corner.Group K) (t : Fin r → Fin K) (n : ℕ) :=
  (physical g (Decode.Seed n)).trans (focus (classes g) (onto g) t _ _)

abbrev part := Setoid.ker (Decode.group p.s.reg x)

def test (z : Universe K n (part p x)) :=
  let g := Decode.group p.s.reg x
  Decode.masked (classes g) (onto g) t (ids g) (Decode.rest p.s.reg x)
    (Decode.sample p.s x t l hv) (view g t n z)

omit [NeZero K] in
include p in
theorem normalized (c : Setoid (Fin r)) :
    ∑ z, Mix.uniformWeight (Universe K n c) z = 1 := by
  have hd := Fintype.card_le_of_surjective _ (surj c)
  rw [Fintype.card_fin] at hd
  have h : Fintype.card (Quotient c × Fin K) ≤ Fintype.card (Corner.Group K) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_right K hd).trans p.large.hB
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le h
  let s : Decode.Seed n := ⟨0,p.seed⟩
  exact Mix.uniform_total ⟨(( (fun _ => Equiv.refl _,fun _ => s),fun _ => (Equiv.refl _,s)),
    fun _ => Equiv.refl _,a)⟩

theorem transport {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    mean f = ∑ z, Mix.uniformWeight X z * f (e z) :=
  (mean_equiv e f).symm.trans (Mix.uniform_mean _)

def average {r K n : ℕ} (c : Setoid (Fin r)) (f : Universe K n c → ℝ) :=
  ∑ z, Mix.uniformWeight (Universe K n c) z * f z

theorem read_average {r K n : ℕ} (c : Setoid (Fin r))
    {C G S : Type} [Fintype C] [Fintype G] [DecidableEq G] [Fintype S] [DecidableEq S]
    (cls : Fin r → C) (hc : Function.Surjective cls) (t' : Fin r → Fin K) (pinned : C ↪ G)
    (e : Universe K n c ≃ Decode.Draw cls hc t' G S)
    (R : Fin r → Equiv.Perm (Fin r) × S)
    (F : Mix.State cls hc t' pinned → PhysicalAverage.Seeds r K S → ℝ) :
    Decode.full cls hc t' pinned R F =
      average c (fun z => Decode.masked cls hc t' pinned R F (e z)) :=
  transport e (Decode.masked cls hc t' pinned R F)

theorem physical_price :
    Decode.pay p.s x t l hv = average (part p x) (test p x t l hv) := by
  let g := Decode.group p.s.reg x
  exact (Decode.full_pay p.s x t l hv).trans
    (read_average (part p x) (classes g) (onto g) t (ids g) (view g t n)
      (Decode.rest p.s.reg x) (Decode.sample p.s x t l hv))

#print axioms read_average
#print axioms normalized
#print axioms transport
#print axioms physical_price
end Dasef.Shared
