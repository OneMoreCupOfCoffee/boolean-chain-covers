import OuterBand
import Prefix

/-! The auxiliary layout is fixed independently of the final grid.
Its only quantitative use here is the available number of free sites. -/
noncomputable section
namespace Dasef.Outer
open Finset Corner Words Chains Gross Filter
open scoped Classical
variable {r K n : ℕ} {T ε U : ℝ}

variable [NeZero (Stamp.modulus r K n)] (p : Prepared r K n T ε) (U : ℝ) (a : Side r)

def good (x : Word n r) := x ∉ exceptions p.s ∧ ∀ i, far n U a i (rank x i)

def base (x : Word n r) (i : Fin r) :=
  rank x i - Safe.observed p.s.reg x (Decode.rule p.s.reg x i) (left i)

def fit (x : Word n r) (i : Fin r) (b : Band) :=
  blockSize r (buckets K) n ≤ 4*(r+1)*b.f ∧ ∀ z ≤ b.f,
    (b.k ≤ z ∧ z ≤ b.k+b.w) ↔ far n U a i (base p x i + z)

theorem observed_le (x : Word n r) (i : Fin r) :
    Safe.observed p.s.reg x (Decode.rule p.s.reg x i) (left i) ≤ rank x i := by
  unfold rank
  rw [← Prefix.cut_size]
  apply card_le_card
  intro k hk
  exact (Prefix.mem_cut x i k).mpr (by rw [(mem_filter.mp hk).2]; exact le_rfl)

theorem bands (x : Word n r) (hx : good p U a x) (i : Fin r) :
    ∃ b : Band, b.f = (univ.filter fun k => k ∈ pool p.s.reg (Decode.rule p.s.reg x i) ∧
      (x k = left i ∨ x k = right i)).card ∧ fit p U a x i b := by
  let j := Decode.rule p.s.reg x i
  obtain ⟨b,hf,_,_,hb,_⟩ := Safe.current p.ready p.s.reg x j
    (p.s.pool_size j) ((regular p x hx.1).2.2 j) 0 (Nat.zero_le _)
  have he : base p x i + Safe.observed p.s.reg x j (left i) = rank x i :=
    Nat.sub_add_cancel (observed_le p x i)
  have hl : Safe.observed p.s.reg x j (left i) ≤ b.f := by rw [hf]; exact Nat.le_add_right _ _
  obtain ⟨c,hc,hm⟩ := clip a i (base p x i) b.f _ hl (n:=n) (U:=U) (by rw [he]; exact hx.2 i)
  refine ⟨c,hc.trans (hf.trans (Central.pair_card x i (pool p.s.reg j))),?_,hm⟩
  rw [hc]
  exact hb

variable {X : Type} {B : X → Fin r → Band} (d : Frame B (pool p.s.reg))

theorem rank_fill (y : X) (z : ∀ i, Finset (Fin (B y i).f)) (i : Fin r) :
    rank (d.fill y z) i = rank (d.base y) i + (z i).card :=
  congrFun (Hull.fill_ranks d y z) i

theorem recover (x : Word n r) (y : X) (hd : d.block y = Decode.rule p.s.reg x)
    (hx : ∃ z, d.fill y z = x) (i : Fin r) : base p x i = rank (d.base y) i := by
  obtain ⟨z,rfl⟩ := hx
  unfold base
  rw [← hd,← Central.left_count p d y z i,rank_fill p d y z i,Nat.add_sub_cancel]

#print axioms observed_le
#print axioms bands
#print axioms rank_fill
#print axioms recover
end Dasef.Outer
