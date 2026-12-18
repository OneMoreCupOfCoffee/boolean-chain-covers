import CornerFrame

/-! A word belongs to a frame exactly when the decoded mask is its base.
The left counts recover the ranks of its subsets. -/
noncomputable section
namespace Dasef.Hull
open Finset Corner Words Chains
open scoped Classical

variable {n r : ℕ} {X J : Type} {S : J → Finset (Fin n)}
    {B : X → Fin r → Band} (d : Frame B S)

def read (a : X) (u : Word n r) (i : Fin r) : Finset (Fin (B a i).f) :=
  decode i (fun k => u ((d.atSite a).symm (.inl ⟨i,k⟩)))

theorem realize (a : X) (u : Word n r)
    (live : ∀ i k, u ((d.atSite a).symm (.inl ⟨i,k⟩)) = left i ∨
      u ((d.atSite a).symm (.inl ⟨i,k⟩)) = right i)
    (fixed : ∀ z, u ((d.atSite a).symm (.inr z)) = d.frozen a z) :
    d.fill a (read d a u) = u := by
  funext x
  obtain ⟨⟨i,k⟩|z,rfl⟩ := (d.atSite a).symm.surjective x
  · rw [d.on_free]
    exact choose_decode i (fun y => u ((d.atSite a).symm (.inl ⟨i,y⟩))) k (live i k)
  · rw [d.on_fixed,fixed]

theorem left_count (a : X) (p : ∀ j, Finset (Fin (B a j).f)) (i : Fin r) :
    (p i).card = (univ.filter fun k => k ∈ S (d.block a i) ∧ d.fill a p k = left i).card := by
  refine card_bij (fun k _ => (d.atSite a).symm (.inl ⟨i,k⟩)) ?_ ?_ ?_
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (d.occupies a i i k).mpr rfl,
      by rw [d.on_free]; simp [chooseLetter,hk]⟩
  · intro k _ l _ he
    have h := Sum.inl.inj ((d.atSite a).symm.injective he)
    simpa using h
  · intro x hx
    obtain ⟨⟨j,k⟩|z,rfl⟩ := (d.atSite a).symm.surjective x
    · obtain ⟨hsite,he⟩ := (mem_filter.mp hx).2
      have hij := (d.occupies a i j k).mp hsite
      subst j
      rw [d.on_free] at he
      refine ⟨k,?_,rfl⟩
      by_contra h
      rw [chooseLetter, ite_eq_right h] at he
      exact distinct i he.symm
    · obtain ⟨hsite,he⟩ := (mem_filter.mp hx).2
      rw [d.on_fixed] at he
      exact ((d.avoids a i z hsite).1 he).elim

theorem outside_mask (b : Fin r → J) (u : Word n r) (k : Fin n)
    (h : ∀ j, k ∉ S j) : Frame.mask (S := S) b u k = u k := by
  unfold Frame.mask
  split
  next he => exact (h _ he.choose_spec.1).elim
  next => rfl

theorem identify (L : d.Labeling) (a : X) (u : Word n r)
    (hm : Frame.mask (S := S) (L.rule u) u = d.base a) : L.rule u = d.block a := by
  refine Eq.trans (L.stable u (d.base a) ?_) (L.identifies a)
  intro k h
  rw [← hm,outside_mask _ _ k h]

theorem unmask (a : X) (u : Word n r)
    (hm : Frame.mask (S := S) (d.block a) u = d.base a) :
    d.fill a (read d a u) = u := by
  apply realize d a u
  · intro i k
    have he := congrFun hm ((d.atSite a).symm (.inl ⟨i,k⟩))
    rw [Frame.base,d.on_free] at he
    unfold Frame.mask at he
    split at he
    next h =>
      have hj := (d.occupies a _ i k).mp h.choose_spec.1
      exact Or.inl (h.choose_spec.2.trans (congrArg left hj))
    next => exact Or.inr (by simpa only [chooseLetter, notMem_empty, ↓reduceIte] using he)
  · intro z
    have he := congrFun hm ((d.atSite a).symm (.inr z))
    rw [Frame.base,d.on_fixed] at he
    unfold Frame.mask at he
    split at he
    next h => exact ((d.avoids a _ z h.choose_spec.1).2 he.symm).elim
    next => exact he

theorem recover (L : d.Labeling) (a : X) (u : Word n r)
    (hm : Frame.mask (S := S) (L.rule u) u = d.base a) :
    ∃ p, d.fill a p = u ∧ ∀ i, (p i).card =
      (univ.filter fun k => k ∈ S (d.block a i) ∧ u k = left i).card := by
  rw [identify d L a u hm] at hm
  have h := unmask d a u hm
  refine ⟨read d a u,h,fun i => ?_⟩
  rw [left_count, h]

theorem member_iff (L : d.Labeling) (a : X) (u : Word n r) :
    Frame.mask (S := S) (L.rule u) u = d.base a ↔ ∃ p, d.fill a p = u := by
  constructor
  · intro hm
    obtain ⟨p,h,_⟩ := recover d L a u hm
    exact ⟨p,h⟩
  · rintro ⟨p,rfl⟩
    have h := L.stable (d.fill a p) (d.base a) fun k hk => d.outside a p k fun _ => hk _
    rw [h,L.identifies,d.reset]

/-- Distinct filled skeletons cannot represent the same word, even without
restricting their ranks to corners or to a band. -/
theorem fill_injective (L : d.Labeling) :
    Function.Injective (fun y : Σ a, ∀ i, Finset (Fin (B a i).f) => d.fill y.1 y.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ he
  change d.fill a p = d.fill b q at he
  have ha : a = b := L.unique (((member_iff d L a _).mpr ⟨p,he⟩).symm.trans
    ((member_iff d L b _).mpr ⟨q,rfl⟩))
  subst b
  have hp : p = q := by
    funext i
    have hr := d.read a p i
    rw [he] at hr
    exact hr.symm.trans (d.read a q i)
  rw [hp]

#print axioms realize
#print axioms left_count
#print axioms outside_mask
#print axioms identify
#print axioms unmask
#print axioms recover
#print axioms member_iff
#print axioms fill_injective
end Dasef.Hull
