import StampJoint
import StampHit
import StockStamp
import RosterApply
import ReserveBand

/-! Simultaneous inputs for the price comparison, at the layer maximum.
The regularity tests on targets remain predicates. Construction of all
tiles and the exceptional-word counts are separate obligations. -/
noncomputable section
namespace Dasef.Stamp
open Filter Finset Corner Words Layout Realization Envelope Drift
open scoped Classical

structure Setup (r K n : ℕ) (T ε : ℝ) (A : Type)
    [AddCommGroup A] [Fintype A] [DecidableEq A] where
  reg : LayoutMap n r K A
  start : Letter r → ℕ
  M : ℝ
  table : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r (seedCount n)
  bad : Finset (Word n r)
  pool_size : ∀ j, (pool reg j).card = blockSize r (buckets K) n
  base : baseAt T n start
  norm : Normalized reg start
  pos : 0 < M
  max : ∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M
  attained : ∃ m : Letter r → ℕ, (∑ c, m c = n) ∧ (Nat.multinomial univ m : ℝ) = M
  small : (bad.card:ℝ) ≤ ε*M
  tested : ∀ x, x ∉ bad → Roster.Pass reg x (length T K n - 1) (SeedDecay.deficit n) table
  stock : ∀ (x : Word n r), Stock.Regular reg x →
    ∀ (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r),
    d.region = reg → d.target = x →
    ∀ (t : Fin r → Fin K) (H : Fin r → Fin K → A),
      enough d t H ∧ ∀ z, let b := marks d t H z
        ∀ j < b.u, Stock.rate r n * ((b.b + b.u - j : ℕ) : ℝ) ≤ ((b.a - j : ℕ) : ℝ)

theorem simultaneous {r : ℕ} {T ε : ℝ} (hr : 0 < r) (ht : 0 < T) (he : 0 < ε) (a : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      0 < K ∧ 1 ≤ root K ∧ 0 < buckets K ∧ 0 < seedCount n ∧
      0 < upper r K n ∧ 0 ≤ Stock.rate r n ∧ Stock.rate r n ≤ 1 ∧
      SeedDecay.deficit n ≤ 1 ∧ 1-ε < keep r K n ∧
      Uniform r K n T ((1/(K:ℝ))^a) ∧ Grid r K n T ε ∧
      ∃ h : NeZero (modulus r K n), letI := h; Nonempty (Setup r K n T ε (ZMod (modulus r K n))) := by
  filter_upwards [Speed.eventually_large r,earlier hr ht a,exceptional hr ht he,keep_limit r he]
    with K h hu hg hprice
  filter_upwards [hu,hg,hprice,normalize h ht,TagLayout.realize r K,exists_margins h.hk ht r,
    eventually_gt_atTop 0,(limits r K).1.eventually (lt_mem_nhds zero_lt_one),
    Stock.actual h,Roster.select r K ht he,
    SeedDecay.deficit_limit.eventually (gt_mem_nhds zero_lt_one)]
    with n hU hG hkeep hN hl hx hn hp hs ho hd
  have hseed : 0 < seedCount n := Nat.ceil_pos.mpr (by positivity)
  let : NeZero (modulus r K n) := ⟨(alphabet h hn).ne'⟩
  obtain ⟨reg,s,labels,e,hsize,htot,hrows,hlabels,heq⟩ := hl (ZMod (modulus r K n))
  have htag : ∀ x, residue reg (e x) = Fibre.tag s labels x := by
    intro x
    rw [← heq x]
    unfold residue
    cases reg (e x) <;> rfl
  obtain ⟨start,hs₁,hs₂⟩ := hx.1
  have hbase : baseAt T n start := ⟨hs₁,hs₂⟩
  obtain ⟨M,hM,hmax,hattain⟩ := LayerCeiling.maximum r n
  obtain ⟨ω,E,hE,hpass⟩ := ho reg M hM hmax
  refine ⟨h.hk,h.ht,Speed.bucket_pos h,hseed,hp,hs.1,hs.2.1,hd.le,hkeep,hU,hG,inferInstance,?_⟩
  exact ⟨⟨reg,start,M,ω,E,hsize,hbase,
    hN (ZMod.card _) reg s labels e htot hrows hlabels htag start hbase,
    hM,hmax,hattain,hE,hpass,hs.2.2 (ZMod.card _) reg s labels e hrows hlabels htag⟩⟩

#print axioms simultaneous
end Dasef.Stamp
