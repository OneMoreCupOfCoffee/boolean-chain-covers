import CornerGroup
import CornerReady

/-! A row for every ordinary block, even for groups excluded by
the prescribed current IDs, plus an extra row for all remaining sites. -/
noncomputable section
namespace Dasef.Census
open Finset Layers Corner Projection Packing
open scoped Classical

variable {r K n : ℕ} {A : Type} (g : Fin r → Group K)

abbrev Ordinary := Block (Pinned.Free (ids g)) (Set.range g) (Fin r)

def lookup : Ordinary g ≃ Group K × Fin r :=
  (Equiv.sumProdDistrib (Pinned.Free (ids g)) (Set.range g) (Fin r)).symm.trans
    (Equiv.prodCongr ((Equiv.sumComm _ _).trans (Restriction.split (ids g))) (Equiv.refl _))

theorem lookup_eq (b : Ordinary g) :
    lookup g b = physical (ids g) b := by
  cases b <;> rfl

theorem ordinary_card : Fintype.card (Ordinary g) = r * buckets K := by
  rw [Fintype.card_congr (lookup g), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm]
  rfl

def size (n : ℕ) (g : Fin r → Group K) : Option (Ordinary g) → ℕ
  | none => n - (r * buckets K) * blockSize r (buckets K) n
  | some _ => blockSize r (buckets K) n

variable (reg : LayoutMap n r K A)

def row (x : Fin n) : Option (Ordinary g) :=
  match reg x with
  | .inr (.inl b) => some ((lookup g).symm b)
  | _ => none

theorem row_iff (x : Fin n) (b : Ordinary g) :
    row g reg x = some b ↔ reg x = .inr (.inl (physical (ids g) b)) := by
  rw [← lookup_eq]
  unfold row
  cases reg x with
  | inl z => simp
  | inr v =>
    cases v with
    | inl b' => simp [Equiv.symm_apply_eq]
    | inr _ => simp

theorem row_fit (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n) :
    ∀ b, tally (row g reg) b = size n g b := by
  have main (b : Ordinary g) : tally (row g reg) (some b) = blockSize r (buckets K) n := by
    rw [tally,Fintype.card_subtype]
    refine Eq.trans ?_ (hsize (physical (ids g) b,(physical (ids g) b).2))
    apply congrArg Finset.card
    ext x
    simp only [pool,mem_filter,row_iff]
  intro b
  cases b with
  | some b => exact main b
  | none =>
    have tot := tally_total (row g reg)
    rw [Fintype.sum_option,Fintype.card_fin] at tot
    simp only [main,sum_const,card_univ,ordinary_card,smul_eq_mul] at tot
    rw [size]
    omega

theorem total_size (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n) :
    ∑ b, size n g b = n := by
  simp_rw [← row_fit g reg hsize]
  rw [tally_total, Fintype.card_fin]

#print axioms lookup_eq
#print axioms ordinary_card
#print axioms row_iff
#print axioms row_fit
#print axioms total_size
end Dasef.Census
