import Stamp
import MixHistory

/-! The cyclic alphabet and the marker tuple measured on a physical word. -/
noncomputable section
namespace Dasef.Decode
open Finset Corner Words Layout
open scoped Classical

abbrev Alphabet (r K n : ℕ) := ZMod (Stamp.modulus r K n)
abbrev Seed (n : ℕ) := Fin (Drift.seedCount n)

def codec (r K n : ℕ) [NeZero (Stamp.modulus r K n)] :
    History.Component r (Corner.Group K) (Seed n) ≃ Alphabet r K n :=
  Fintype.equivOfCardEq (by
    unfold History.Component Seed Alphabet
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin,ZMod.card,Stamp.modulus,Nat.mul_assoc,buckets])

def unpack (r K n : ℕ) [NeZero (Stamp.modulus r K n)] :
    Alphabet r K n ≃ (Corner.Group K × Equiv.Perm (Fin r) × Seed n) :=
  (codec r K n).symm

variable {r K n : ℕ} (reg : LayoutMap n r K (Alphabet r K n)) (x : Word n r)

def hash : Fin r → Alphabet r K n :=
  (∑ i, contribution (Stamp.residue reg i) (x i)).2

theorem hash_sum (j : Fin r) :
    hash reg x j = ∑ i, match reg i with
      | .inl (k,z) => if k = j ∧ (x i).val ≤ j.val then z else 0
      | .inr _ => 0 := by
  rw [hash, Prod.snd_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold Stamp.residue
  rcases reg i with ⟨k,z⟩|b
  · by_cases he : k = j
    · subst k
      by_cases h : (x i).val ≤ j.val <;> simp [contribution,h]
    · by_cases h : (x i).val ≤ k.val <;> simp [contribution,he,h]
  · rfl

theorem pool_site {A : Type} (f : LayoutMap n r K A) {i : Fin n} {j : Query r K}
    (h : i ∈ pool f j) : f i = .inr (.inl j.1) :=
  (mem_filter.mp h).2

theorem hash_stable (y : Word n r)
    (h : ∀ i, (∀ j, i ∉ pool reg j) → x i = y i) : hash reg x = hash reg y := by
  funext k
  rw [hash_sum,hash_sum]
  refine sum_congr rfl fun i _ => ?_
  cases hr : reg i with
  | inl z =>
    have he : x i = y i := h i (fun j hj => by
      have hh := pool_site reg hj
      rw [hr] at hh
      contradiction)
    rw [he]
  | inr b => rfl

variable [NeZero (Stamp.modulus r K n)]

def group := History.key (codec r K n) (hash reg x)
def perm (j : Fin r) := (unpack r K n (hash reg x j)).2.1
def seed (j : Fin r) := (unpack r K n (hash reg x j)).2.2

theorem encode (j : Fin r) :
    codec r K n (group reg x j,perm reg x j,seed reg x j) = hash reg x j :=
  (codec r K n).apply_symm_apply (hash reg x j)

#print axioms hash_sum
#print axioms pool_site
#print axioms hash_stable
#print axioms encode
end Dasef.Decode
