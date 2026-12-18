import Layout
import Compression
import Mathlib.Logic.Relation

/-!
# Invariance of the two-letter regions under physical changes

The change relation reads the site regions and scheduled blocks only.
It allows either direction inside each designated pair, including changes
on many sites at once. Any more restrictive sequence of marker steps and
block redraws therefore preserves the same invariant.
-/

noncomputable section
namespace Dasef.Layout.Plan
open Words Designation Relation
open scoped Classical

variable {Ω I G R A : Type} {r : ℕ} (d : Plan Ω I G R A r)

/-- The unique cut, if any, allowed to affect a physical site. -/
def serves (x : Ω) (j : Fin r) : Prop :=
  (∃ a, d.region x = .inl (j,a)) ∨
  (∃ i, d.region x = .inr (.inl (d.block i)) ∧ d.cut i = j)

theorem serves_unique {x : Ω} {j k : Fin r} (h : d.serves x j) (h' : d.serves x k) :
    j = k := by
  rcases h with ⟨a,ha⟩ | ⟨i,hi,rfl⟩ <;> rcases h' with ⟨b,hb⟩ | ⟨l,hl,rfl⟩
  · exact congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hb))
  · cases ha.symm.trans hl
  · cases hi.symm.trans hb
  · exact congrArg d.cut (d.block.injective (Sum.inl.inj (Sum.inr.inj (hi.symm.trans hl))))

def inPair (j : Fin r) (a : Letter r) : Prop := a = left j ∨ a = right j

def allowedSite (x : Ω) (a b : Letter r) : Prop :=
  a = b ∨ ∃ j, d.serves x j ∧ inPair j a ∧ inPair j b

def allowed (u v : Ω → Letter r) : Prop := ∀ x, d.allowedSite x (u x) (v x)

theorem allowed_equivalence : Equivalence d.allowed := by
  refine ⟨fun _ _ => .inl rfl, ?_, ?_⟩
  · intro u v h x
    rcases h x with he | ⟨j,hj,hu,hv⟩
    · exact .inl he.symm
    · exact .inr ⟨j,hj,hv,hu⟩
  · intro u v w h h' x
    rcases h x with he | ⟨j,hj,hu,hv⟩
    · rw [he]
      exact h' x
    rcases h' x with he | ⟨k,hk,_,hw⟩
    · exact .inr ⟨j,hj,hu,he ▸ hv⟩
    · exact .inr ⟨j,hj,hu,(d.serves_unique hj hk).symm ▸ hw⟩

private theorem pair_of_allowed {x : Ω} {a b : Letter r} {j : Fin r}
    (h : d.allowedSite x a b) (hs : d.serves x j) (hb : inPair j b) : inPair j a := by
  rcases h with he | ⟨k,hk,ha,_⟩
  · exact he.symm ▸ hb
  · exact d.serves_unique hk hs ▸ ha

private theorem eq_of_frozen (x : d.Frozen) (a : Letter r)
    (h : d.allowedSite x.val a (d.target x.val)) : a = d.target x.val := by
  rcases h with he | ⟨j,hj,_,ht⟩
  · exact he
  rcases hj with ⟨z,hz⟩ | ⟨i,hi,rfl⟩
  · exact (x.property.1 (j,z) ⟨hz,ht⟩).elim
  · exact (x.property.2 i ⟨hi,ht⟩).elim

variable [Fintype Ω] {m : Tag r A → Marker} {p : I → Block}
    (hm : ∀ z, d.mf z = (m z).f) (hb : ∀ i, d.bf i = (p i).f)

/-- A start matches exactly when its letters agree with the target up to
changes inside the scheduled pairs. This does not impose a direction,
cardinality or probability on the actual updates. -/
theorem matches_iff_allowed (u : Ω → Letter r) :
    (d.atlas hm hb).matchesWord u ↔ d.allowed u d.target := by
  constructor
  · intro h x
    obtain ⟨s,rfl⟩ := (d.atlas hm hb).label.symm.surjective x
    rcases s with ⟨z,t⟩ | ⟨i,t⟩ | y
    · have hz := (d.markerSite hm z t).property
      exact .inr ⟨z.1,.inl ⟨z.2,hz.1⟩,h.1 z t,hz.2⟩
    · have hi := (d.blockSite hb i t).property
      exact .inr ⟨d.cut i,.inr ⟨i,hi.1,rfl⟩,h.2.1 i t,hi.2⟩
    · exact .inl (h.2.2 y)
  · intro h
    refine ⟨?_,?_,fun y => d.eq_of_frozen y _ (h y.val)⟩
    · intro z t
      have hz := (d.markerSite hm z t).property
      exact d.pair_of_allowed (j := z.1) (h (d.markerSite hm z t).val) (.inl ⟨z.2,hz.1⟩) hz.2
    · intro i t
      have hi := (d.blockSite hb i t).property
      exact d.pair_of_allowed (j := d.cut i) (h (d.blockSite hb i t).val)
        (.inr ⟨i,hi.1,rfl⟩) hi.2

variable {step : (Ω → Letter r) → (Ω → Letter r) → Prop}
    {u v : Ω → Letter r}

theorem invariant (hs : step ≤ d.allowed) (h : ReflTransGen step u v) :
    (d.atlas hm hb).matchesWord u ↔ (d.atlas hm hb).matchesWord v := by
  have he := d.allowed_equivalence
  have huv := reflTransGen_le_of_equivalence_of_le he hs u v h
  rw [d.matches_iff_allowed hm hb, d.matches_iff_allowed hm hb]
  exact ⟨he.trans (he.symm huv),he.trans huv⟩

theorem cannot_reach (hs : step ≤ d.allowed) (hu : ¬(d.atlas hm hb).matchesWord u) :
    ¬ ReflTransGen step u d.target :=
  fun h => hu ((d.invariant hm hb hs h).mpr (d.target_matches hm hb))

/-- In any finite weighted experiment, the total weight of successful
histories from a mismatched word is zero. Success can mean arrival at
any compatible tile member, even if that member differs from the target. -/
theorem zero_success_weight {T : Type} (s : Finset T) (finish : T → Ω → Letter r)
    (weight : T → ℝ) (success : T → Prop) [DecidablePred success]
    (hs : step ≤ d.allowed) (hu : ¬(d.atlas hm hb).matchesWord u)
    (hp : ∀ t ∈ s, success t → ReflTransGen step u (finish t))
    (ht : ∀ t ∈ s, success t → (d.atlas hm hb).matchesWord (finish t)) :
    (∑ t ∈ s.filter success, weight t) = 0 := by
  apply Finset.sum_eq_zero
  intro t h
  obtain ⟨hts,hg⟩ := Finset.mem_filter.mp h
  exact (hu ((d.invariant hm hb hs (hp t hts hg)).mpr (ht t hts hg))).elim

theorem kernel_zero [Fintype I] [Fintype A] (hu : ¬ d.allowed u d.target) :
    (d.atlas hm hb).kernel u = 0 := by
  unfold Atlas.kernel
  split
  · next h => exact (hu ((d.matches_iff_allowed hm hb u).mp h)).elim
  · rfl

#print axioms serves_unique
#print axioms allowed_equivalence
#print axioms matches_iff_allowed
#print axioms invariant
#print axioms cannot_reach
#print axioms zero_success_weight
#print axioms kernel_zero
end Dasef.Layout.Plan
