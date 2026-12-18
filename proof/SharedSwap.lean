import DecodeMask

/-! Swap both components at every current slot against an extra vector.
A fresh vector is kept, so this is a permutation of the full product. -/
noncomputable section
namespace Dasef.Shared
open Realization

abbrev Swap (r K : ℕ) (S : Type) :=
  Decode.Extra r K S × (Fin r → Equiv.Perm (Fin r) × S)

variable {r K : ℕ} {S : Type} (t : Fin r → Fin K)

def switch (z : Swap r K S) : Swap r K S :=
  ((fun i => if i.2 = t i.1 then (z.2 i.1).1 else z.1.1 i,
    fun i => if i.2 = t i.1 then (z.2 i.1).2 else z.1.2 i),
   fun j => (z.1.1 (j,t j),z.1.2 (j,t j)))

theorem involution : Function.Involutive (switch (S := S) t) := by
  intro z
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext i
    obtain ⟨j,k⟩ := i
    by_cases h : k = t j <;> simp [switch,h]
  · funext i
    obtain ⟨j,k⟩ := i
    by_cases h : k = t j <;> simp [switch,h]
  · funext j
    simp [switch]

def exchange : Equiv.Perm (Swap r K S) where
  toFun := switch t
  invFun := switch t
  left_inv := involution t
  right_inv := involution t

theorem exchange_symm : (exchange (S := S) t).symm = exchange t := rfl

variable (z : Swap r K S)

theorem exchange_exchange : exchange t (exchange t z) = z := involution t z

theorem exchange_vector :
    (exchange t z).2 = fun j => (z.1.1 (j,t j),z.1.2 (j,t j)) := rfl

theorem exchange_vector_apply (j : Fin r) :
    (exchange t z).2 j = (z.1.1 (j,t j),z.1.2 (j,t j)) := rfl

theorem exchange_perm (i : Index r K) :
    (exchange t z).1.1 i = if i.2 = t i.1 then (z.2 i.1).1 else z.1.1 i := rfl

theorem exchange_seed (i : Index r K) :
    (exchange t z).1.2 i = if i.2 = t i.1 then (z.2 i.1).2 else z.1.2 i := rfl

theorem exchange_extra (i : Index r K) :
    ((exchange t z).1.1 i,(exchange t z).1.2 i) =
      if i.2 = t i.1 then z.2 i.1 else (z.1.1 i,z.1.2 i) := by
  rw [exchange_perm,exchange_seed]
  split <;> rfl

theorem exchange_current (j : Fin r) :
    ((exchange t z).1.1 (j,t j),(exchange t z).1.2 (j,t j)) = z.2 j := by
  rw [exchange_extra,ite_eq_left rfl]

theorem exchange_other (i : Index r K) (h : i.2 ≠ t i.1) :
    (exchange t z).1.1 i = z.1.1 i ∧ (exchange t z).1.2 i = z.1.2 i := by
  rw [exchange_perm,exchange_seed,ite_eq_right h,ite_eq_right h]
  exact ⟨rfl,rfl⟩

#print axioms involution
#print axioms exchange_symm
#print axioms exchange_exchange
#print axioms exchange_vector
#print axioms exchange_vector_apply
#print axioms exchange_perm
#print axioms exchange_seed
#print axioms exchange_extra
#print axioms exchange_current
#print axioms exchange_other
end Dasef.Shared
