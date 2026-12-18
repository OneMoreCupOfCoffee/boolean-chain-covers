import CornerCell
import WordSites

/-! Distinct skeletons cannot spend the same word on a fixed corner.
Only the pool of current blocks can vary. All markers belong to the
complement of this pool and determine the selected block indices. -/
noncomputable section
namespace Dasef.Corner
open Finset Chains Words
open scoped Classical

variable {A J : Type} {r n : ℕ}

abbrev Free (b : Fin r → Band) := Σ j, Fin (b j).f
abbrev Word (n r : ℕ) := Fin n → Letter r

/-- Use one canonical representative per skeleton, assigning the larger
letter to each free position. It need not lie in the grid. -/
structure Frame (B : A → Fin r → Band) (S : J → Finset (Fin n)) where
  fixed : A → ℕ
  atSite : ∀ a, Fin n ≃ (Free (B a) ⊕ Fin (fixed a))
  frozen : ∀ a, Fin (fixed a) → Letter r
  block : A → Fin r → J
  occupies : ∀ a i j k, (atSite a).symm (.inl ⟨j,k⟩) ∈ S (block a i) ↔ i = j
  avoids : ∀ a i z, (atSite a).symm (.inr z) ∈ S (block a i) →
    frozen a z ≠ left i ∧ frozen a z ≠ right i

variable {B : A → Fin r → Band} {S : J → Finset (Fin n)}
namespace Frame
variable (d : Frame B S)

def fill (a : A) (p : ∀ j, Finset (Fin (B a j).f)) : Word n r := fun x =>
  match d.atSite a x with
  | .inl ⟨i,k⟩ => chooseLetter i (p i) k
  | .inr z => d.frozen a z

def base (a : A) := d.fill a (fun _ => ∅)

theorem on_free (a : A) (p : ∀ j, Finset (Fin (B a j).f)) (i : Fin r) (k) :
    d.fill a p ((d.atSite a).symm (.inl ⟨i,k⟩)) = chooseLetter i (p i) k := by
  simp [fill]

theorem on_fixed (a : A) (p : ∀ j, Finset (Fin (B a j).f)) (z) :
    d.fill a p ((d.atSite a).symm (.inr z)) = d.frozen a z := by
  simp [fill]

theorem outside (a : A) (p : ∀ j, Finset (Fin (B a j).f)) (x : Fin n)
    (hx : ∀ i, x ∉ S (d.block a i)) : d.fill a p x = d.base a x := by
  obtain ⟨⟨i,k⟩|z,rfl⟩ := (d.atSite a).symm.surjective x
  · exact (hx i ((d.occupies a i i k).mpr rfl)).elim
  · rw [base,on_fixed,on_fixed]

def mask {S : J → Finset (Fin n)} (b : Fin r → J) (w : Word n r) : Word n r := fun x =>
  if h : ∃ i, x ∈ S (b i) ∧ w x = left i then right h.choose else w x

theorem reset (a : A) (p : ∀ j, Finset (Fin (B a j).f)) :
    mask (S := S) (d.block a) (d.fill a p) = d.base a := by
  funext x
  obtain ⟨⟨i,k⟩|z,rfl⟩ := (d.atSite a).symm.surjective x
  · simp only [mask,base,on_free]
    split
    next h =>
      have hi := (d.occupies a _ i k).mp h.choose_spec.1
      exact (congrArg right hi).trans (by simp [chooseLetter])
    next h =>
      have hn : k ∉ p i := by
        intro hk
        exact h ⟨i,(d.occupies a i i k).mpr rfl,by simp [chooseLetter,hk]⟩
      simp [chooseLetter,hn]
  · simp only [mask,base,on_fixed]
    split
    next h =>
      obtain ⟨i,hi,hf⟩ := h
      exact ((d.avoids a i z hi).1 hf).elim
    next => rfl

theorem read (a : A) (p : ∀ j, Finset (Fin (B a j).f)) (i : Fin r) :
    Words.decode i (fun k : Fin (B a i).f =>
      d.fill a p ((d.atSite a).symm (.inl ⟨i,k⟩))) = p i := by
  simp only [on_free,decode_choose]

/-- The rule can depend on every marker but must agree whenever two
words agree off the entire pool of tested blocks. -/
structure Labeling where
  rule : Word n r → Fin r → J
  stable : ∀ u v, (∀ x, (∀ j, x ∉ S j) → u x = v x) → rule u = rule v
  identifies : ∀ a, rule (d.base a) = d.block a
  unique : Function.Injective d.base

def render (c : (Fin r → Bool)) (x : Corners B c) : Word n r :=
  d.fill x.1 (fun i => (x.2 i).val)

theorem inject (L : d.Labeling) (c : (Fin r → Bool)) : Function.Injective (d.render c) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ he
  change d.fill a (fun i => (p i).val) = d.fill b (fun i => (q i).val) at he
  have det (a : A) (p : Choices (B a) c) :
      L.rule (d.fill a (fun i => (p i).val)) = d.block a :=
    (L.stable _ _ fun x hx => d.outside a _ x fun _ => hx _).trans (L.identifies a)
  have hid : d.block a = d.block b := by rw [← det a p, ← det b q, he]
  have ha : a = b := by
    apply L.unique
    rw [← d.reset a (fun i => (p i).val), ← d.reset b (fun i => (q i).val), he,hid]
  subst b
  have hp : p = q := by
    funext i
    apply Subtype.ext
    have hr := d.read a (fun j => (p j).val) i
    rw [he] at hr
    exact hr.symm.trans (d.read a (fun j => (q j).val) i)
  rw [hp]

#print axioms on_free
#print axioms on_fixed
#print axioms outside
#print axioms reset
#print axioms read
#print axioms inject
end Frame
end Dasef.Corner
