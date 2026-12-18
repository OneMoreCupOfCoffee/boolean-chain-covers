import SpeedBase

/-! Layouts realizing all physical label multiplicities and all block sizes.
The labels may coincide and need no distributional hypothesis. -/
noncomputable section
namespace Dasef.Speed
open Corner Layout Finset Filter
open scoped Classical

variable {r K n : ℕ} {Z : Type}

abbrev Sites (r K n : ℕ) :=
  (Fin r × Fin (regionSize n)) ⊕
    (((Corner.Group K × Fin r) × Fin (blockSize r (buckets K) n)) ⊕
      Fin (n - (r*regionSize n + r*buckets K*blockSize r (buckets K) n)))

theorem sites_card (h : r * regionSize n ≤ n) :
    Fintype.card (Sites r K n) = n := by
  have hd : r*buckets K*blockSize r (buckets K) n ≤ n - r*regionSize n :=
    Nat.mul_div_le _ _
  unfold Sites
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  change r * regionSize n + (buckets K * r * blockSize r (buckets K) n + _) = _
  rw [Nat.mul_comm (buckets K) r]
  omega

def realize (e : Fin n ≃ Sites r K n) (labels : Fin r → Fin (regionSize n) → Z) :
    LayoutMap n r K Z := fun x =>
  match e x with
  | .inl (j,i) => .inl (j,labels j i)
  | .inr (.inl (b,_)) => .inr (.inl b)
  | .inr (.inr _) => .inr (.inr ())

theorem pool_size (e : Fin n ≃ Sites r K n)
    (labels : Fin r → Fin (regionSize n) → Z) (j : Query r K) :
    (pool (realize e labels) j).card = blockSize r (buckets K) n := by
  symm
  let s := blockSize r (buckets K) n
  refine Eq.trans (b := (univ : Finset (Fin s)).card) (by rw [card_univ,Fintype.card_fin]) ?_
  refine card_bij (fun i _ => e.symm (.inr (.inl (j.1,i)))) ?_ ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [realize]
  · intro i _ k _ he
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (e.symm.injective he)))).2
  · intro x hx
    have hh := (mem_filter.mp hx).2
    unfold realize at hh
    rcases he : e x with ⟨a,i⟩|⟨b,i⟩|i <;> rw [he] at hh <;> simp at hh
    exact ⟨i,mem_univ _,by rw [Equiv.symm_apply_eq,he,hh]⟩

theorem label_count (e : Fin n ≃ Sites r K n)
    (labels : Fin r → Fin (regionSize n) → Z) (j : Fin r) (z : Z) :
    (univ.filter fun x => realize e labels x = .inl (j,z)).card =
      (univ.filter fun i => labels j i = z).card := by
  symm
  refine card_bij (fun i _ => e.symm (.inl (j,i))) ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [realize,(mem_filter.mp hi).2]
  · intro i _ k _ he
    exact (Prod.mk.inj (Sum.inl.inj (e.symm.injective he))).2
  · intro x hx
    have hh := (mem_filter.mp hx).2
    unfold realize at hh
    rcases he : e x with ⟨a,i⟩|⟨b,i⟩|i <;> rw [he] at hh <;> simp at hh
    obtain ⟨rfl,hz⟩ := hh
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,by rw [Equiv.symm_apply_eq,he]⟩

theorem layout (r K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Z : Type) (labels : Fin r → Fin (regionSize n) → Z),
      ∃ reg : LayoutMap n r K Z,
        (∀ j, (pool reg j).card = blockSize r (buckets K) n) ∧
        ∀ j z, (univ.filter fun x => reg x = .inl (j,z)).card =
          (univ.filter fun i => labels j i = z).card := by
  filter_upwards [reserve_small r] with n hn
  intro Z labels
  let e : Fin n ≃ Sites r K n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,sites_card hn])
  exact ⟨realize e labels,pool_size e labels,label_count e labels⟩

#print axioms sites_card
#print axioms pool_size
#print axioms label_count
#print axioms layout
end Dasef.Speed
