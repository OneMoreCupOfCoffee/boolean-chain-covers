import GrossReady

/-! Retain the physical marker row-size estimate available at the layout
construction. The original prepared data do not include this estimate. -/
noncomputable section
namespace Dasef.Joint
open Filter Topology Finset Corner Words Layout Realization Envelope Drift Stamp Gross
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ}

def stock [NeZero (modulus r K n)] (p : Prepared r K n T ε) : Prop :=
  ∀ z, scale n ^ 3 ≤ ((Gross.row p.s.reg (.inr z)).card : ℝ)

theorem prepare_stock (hr : 0 < r) (ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ h : NeZero (modulus r K n), letI := h; ∃ p : Prepared r K n T ε, stock p := by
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
  refine ⟨inferInstance,⟨⟨y,h,hready,hseed,hp,hs.1,hs.2.1,hd.le,hkeep,hG,?_⟩,fun z => hrow (.inr z)⟩⟩
  change ((E ∪ bad reg).card:ℝ) ≤ 2*ε*M
  have hu : ((E ∪ bad reg).card:ℝ) ≤ E.card + ((bad reg).card:ℝ) := by
    exact_mod_cast card_union_le E (bad reg)
  linarith


#print axioms prepare_stock
end Dasef.Joint
