import Layout

/-! Enumeration is tied to the predicate itself. Proof irrelevance handles
the witnesses of its cardinality once the predicates have been identified. -/
noncomputable section
namespace Dasef.Joint
open Words Finset
open scoped Classical
variable {Ω : Type} [Fintype Ω]

def num (P : Ω → Prop) := Fintype.card {x // P x}

def raw {f : ℕ} (P : Ω → Prop) (h : num P = f) (u : Fin f) :=
  ((Fintype.equivFinOfCardEq h).symm u).val

theorem raw_eq {P Q : Ω → Prop} (h : P = Q) {f g : ℕ}
    (hp : num P = f) (hq : num Q = g) (he : f = g) (u : Fin f) :
    raw P hp u = raw Q hq (Fin.cast he u) := by
  subst Q g
  rfl

theorem raw_decode {P Q : Ω → Prop} (h : P = Q) {f g r : ℕ}
    (hp : num P = f) (hq : num Q = g) (j : Fin r) (y : Ω → Letter r) :
    HEq (decode j (fun u => y (raw P hp u))) (decode j (fun u => y (raw Q hq u))) := by
  subst Q f g
  rfl

theorem family_heq {I : Type} {B : ℕ → Type} {f g : I → ℕ} (he : f = g)
    {a : ∀ i, B (f i)} {b : ∀ i, B (g i)} (h : ∀ i, HEq (a i) (b i)) : HEq a b := by
  subst g
  apply heq_of_eq
  funext i
  exact eq_of_heq (h i)

theorem cast_image {f g : ℕ} (h : f = g) {a : Finset (Fin f)} {b : Finset (Fin g)}
    (he : HEq a b) : a.map (finCongr h).toEmbedding = b := by
  subst g
  rw [eq_of_heq he]
  ext i
  simp

theorem card_eq {f g : ℕ} (h : f = g) {a : Finset (Fin f)} {b : Finset (Fin g)}
    (he : HEq a b) : a.card = b.card := by
  rw [← cast_image h he,card_map]

#print axioms raw_eq
#print axioms raw_decode
#print axioms family_heq
#print axioms cast_image
#print axioms card_eq
end Dasef.Joint
