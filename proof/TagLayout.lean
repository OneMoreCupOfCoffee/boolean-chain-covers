import DriftDenom
import DriftBalance
import SpeedLayout

/-! Identify the physical marker rows of the ordinary block layout
with the sites of the initial fibre estimate, before choosing a plan. -/
noncomputable section
namespace Dasef.TagLayout
open Corner Finset Filter
open scoped Classical

abbrev Rest (r K n : ℕ) :=
  ((Corner.Group K × Fin r) × Fin (blockSize r (buckets K) n)) ⊕
    Fin (n - (r*regionSize n + r*buckets K*blockSize r (buckets K) n))

def rows (r K n : ℕ) : Option (Fin r) → ℕ
  | none => Fintype.card (Rest r K n)
  | some _ => regionSize n

def identify (r K n : ℕ) : Layers.Sites (rows r K n) ≃ Speed.Sites r K n where
  toFun
    | ⟨none,i⟩ => .inr ((Fintype.equivFin (Rest r K n)).symm i)
    | ⟨some j,i⟩ => .inl (j,i)
  invFun
    | .inr x => ⟨none,Fintype.equivFin (Rest r K n) x⟩
    | .inl (j,i) => ⟨some j,i⟩
  left_inv := by
    rintro ⟨_|j,i⟩
    · exact congrArg (fun k : Fin (rows r K n none) => (⟨none,k⟩ : Layers.Sites (rows r K n)))
        ((Fintype.equivFin (Rest r K n)).apply_symm_apply i)
    · rfl
  right_inv := by
    rintro (⟨j,i⟩|x)
    · rfl
    · simp

theorem realize (r K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      ∃ (reg : LayoutMap n r K A) (s : Option (Fin r) → ℕ)
        (ρ : ∀ j, Fin (s (some j)) → A) (e : Layers.Sites s ≃ Fin n),
        (∀ j, (pool reg j).card = blockSize r (buckets K) n) ∧
        (∑ j, s j = n) ∧ (∀ j, s (some j) = regionSize n) ∧ Fibre.Balanced s ρ ∧
        ∀ x, (match reg (e x) with
          | .inl z => some z
          | .inr _ => none) = Fibre.tag s ρ x := by
  filter_upwards [reserve_small r] with n hn A _ _ _
  obtain ⟨ρ,hρ⟩ := Drift.balanced A (rows r K n)
  let f : Fin n ≃ Speed.Sites r K n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Speed.sites_card hn])
  let e := (identify r K n).trans f.symm
  have hs : ∑ j, rows r K n j = n := by
    simpa only [Layers.Sites, Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr e
  refine ⟨Speed.realize f ρ,rows r K n,ρ,e,Speed.pool_size f ρ,hs,fun _ => rfl,hρ,?_⟩
  rintro ⟨_|j,i⟩
  · simp only [Speed.realize,e,Equiv.trans_apply,Equiv.apply_symm_apply,identify,
      Equiv.coe_fn_mk,Fibre.tag]
    cases (Fintype.equivFin (Rest r K n)).symm i <;> rfl
  · simp only [Speed.realize,e,Equiv.trans_apply,Equiv.apply_symm_apply,identify,
      Equiv.coe_fn_mk,Fibre.tag]

#print axioms realize
end Dasef.TagLayout
