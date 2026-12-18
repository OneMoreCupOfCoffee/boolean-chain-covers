import Gross
import SafeBand
import StampSetup
import DecodeHash

/-! One layout and a single set of exceptional words for the entire
central grid. The original random experiment is unchanged. -/
noncomputable section
namespace Dasef.Gross
open Filter Topology Finset Corner Words Layout Realization Envelope Drift Stamp
open scoped Classical

def exceptions {r K n : ℕ} {T ε : ℝ} {A : Type}
    [AddCommGroup A] [Fintype A] [DecidableEq A] (s : Setup r K n T ε A) :=
  s.bad ∪ bad s.reg

structure Prepared (r K n : ℕ) (T ε : ℝ) [NeZero (modulus r K n)] where
  s : Setup r K n T ε (Decode.Alphabet r K n)
  large : Speed.Large r K
  ready : Safe.Ready r K n T
  seed : 0 < seedCount n
  price : 0 < Stamp.upper r K n
  rate0 : 0 ≤ Stock.rate r n
  rate1 : Stock.rate r n ≤ 1
  deficit : SeedDecay.deficit n ≤ 1
  keep : 1-ε < Stamp.keep r K n
  grid : Grid r K n T ε
  small : ((exceptions s).card:ℝ) ≤ 2*ε*s.M

variable {r K n : ℕ} {T ε : ℝ}

theorem prepare (hr : 0 < r) (ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ h : NeZero (modulus r K n), letI := h; Nonempty (Prepared r K n T ε) := by
  filter_upwards [Speed.eventually_large r,exceptional hr ht he,keep_limit r he]
    with K h hg hprice
  filter_upwards [hg,hprice,normalize h ht,TagLayout.realize r K,exists_margins h.hk ht r,
    eventually_gt_atTop 0,(limits r K).1.eventually (lt_mem_nhds zero_lt_one),
    Stock.actual h,Roster.select r K ht he,
    SeedDecay.deficit_limit.eventually (gt_mem_nhds zero_lt_one),
    sizes hr h,Safe.ready hr h.hk ht.le,(decay r).eventually (gt_mem_nhds he)]
    with n hG hkeep hN hl hx hn hp hs ho hd hrowsize hready hcost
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
  let y : Setup r K n T ε (Decode.Alphabet r K n) :=
    ⟨reg,start,M,ω,E,hsize,hbase,
    hN (ZMod.card _) reg s labels e htot hrows hlabels htag start hbase,
    hM,hmax,hattain,hE,hpass,hs.2.2 (ZMod.card _) reg s labels e hrows hlabels htag⟩
  have hrow := hrowsize (ZMod.card _) reg hsize s labels e hrows hlabels htag
  have hbad := (Gross.count reg (by unfold scale; positivity) hrow hM hmax).trans
    (mul_le_mul_of_nonneg_right hcost.le hM.le)
  refine ⟨inferInstance,⟨⟨y,h,hready,hseed,hp,hs.1,hs.2.1,hd.le,hkeep,hG,?_⟩⟩⟩
  change ((E ∪ bad reg).card:ℝ) ≤ 2*ε*M
  have hu : ((E ∪ bad reg).card:ℝ) ≤ E.card + ((bad reg).card:ℝ) := by
    exact_mod_cast card_union_le E (bad reg)
  linarith

variable [NeZero (modulus r K n)] (p : Prepared r K n T ε)

theorem regular (x : Word n r) (hx : x ∉ exceptions p.s) :
    x ∉ p.s.bad ∧ Stock.Regular p.s.reg x ∧ ∀ j, Safe.good (pool p.s.reg j) x := by
  have hg := passes (show x ∉ bad p.s.reg from fun h => hx (mem_union_right _ h))
  refine ⟨fun h => hx (mem_union_left _ h),Safe.marker p.s.reg x ?_,fun j => hg (.inl j.1)⟩
  intro z
  have eq : row p.s.reg (.inr z) = univ.filter (fun k => p.s.reg k = .inl z) := by
    unfold row
    exact (show ∀ a b : DecidablePred (fun k => p.s.reg k = .inl z),
      @Finset.filter _ (fun k => p.s.reg k = .inl z) a univ =
      @Finset.filter _ (fun k => p.s.reg k = .inl z) b univ from
        fun a b => by rw [Subsingleton.elim a b]) _ _
  rw [← eq]
  exact hg (.inr z)

#print axioms prepare
#print axioms regular
end Dasef.Gross
