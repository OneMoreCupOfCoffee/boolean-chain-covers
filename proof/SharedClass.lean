import MixSync

/-! A bijective renaming of the classes changes neither the least
member nor the permutation attached to any cut. -/
noncomputable section
namespace Dasef.Shared
open Layout.Schedule Finset
open scoped Classical

variable {r K : ℕ} {C D : Type}
  (cls : Fin r → C) (hc : Function.Surjective cls)
  (cls' : Fin r → D) (hd : Function.Surjective cls')
  (e : C ≃ D) (he : ∀ i, e (cls i) = cls' i)

include he in
theorem leader_eq (c : C) : leader cls hc c = leader cls' hd (e c) := by
  apply le_antisymm
  · have h : cls (leader cls' hd (e c)) = c := e.injective
      ((he _).trans (leader_class cls' hd _))
    have hh := leader_le cls hc (leader cls' hd (e c))
    rw [h] at hh
    exact hh
  · have h : cls' (leader cls hc c) = e c :=
      (he _).symm.trans (congrArg e (leader_class cls hc c))
    have hh := leader_le cls' hd (leader cls hc c)
    rw [h] at hh
    exact hh

include he in
theorem position_eq (j : Fin r) : position cls j = position cls' j := by
  apply Fin.ext
  change (before cls j).card = (before cls' j).card
  apply congrArg Finset.card
  ext i
  simp only [before,mem_filter,← he,Equiv.apply_eq_iff_eq]

include he in
theorem chief_range :
    Set.range (Mix.chief cls hc) = Set.range (Mix.chief cls' hd) := by
  ext i
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨e c,(leader_eq cls hc cls' hd e he c).symm⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨c,rfl⟩ := e.surjective d
    exact ⟨c,leader_eq cls hc cls' hd e he c⟩

include he in
theorem follower_iff (i : Fin r) :
    i ∈ (Set.range (Mix.chief cls hc))ᶜ ↔ i ∈ (Set.range (Mix.chief cls' hd))ᶜ := by
  rw [chief_range cls hc cls' hd e he]

def tableEquiv (K : ℕ) : Mix.Table cls hc K ≃ Mix.Table cls' hd K where
  toFun u i := u ⟨i.val,(follower_iff cls hc cls' hd e he i.val).mpr i.property⟩
  invFun v i := v ⟨i.val,(follower_iff cls hc cls' hd e he i.val).mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem extend_eq (u : Mix.Table cls hc K) :
    Mix.extend cls' hd (tableEquiv cls hc cls' hd e he K u) = Mix.extend cls hc u := by
  funext i
  by_cases h : i ∈ (Set.range (Mix.chief cls hc))ᶜ
  · have h' := (follower_iff cls hc cls' hd e he i).mp h
    rw [Mix.extend,Mix.extend,dite_eq_left h',dite_eq_left h]
    rfl
  · have h' := mt (follower_iff cls hc cls' hd e he i).mpr h
    rw [Mix.extend,Mix.extend,dite_eq_right h',dite_eq_right h]

include he in
theorem now_eq (t : Fin r → Fin K) (c : C) :
    Mix.now cls' hd t (e c) = Mix.now cls hc t c :=
  congrArg t (leader_eq cls hc cls' hd e he c).symm

theorem agree_eq (t : Fin r → Fin K) (u : Mix.Table cls hc K) :
    Mix.agree cls' hd t (tableEquiv cls hc cls' hd e he K u) ↔ Mix.agree cls hc t u := by
  rw [Mix.agree_iff,Mix.agree_iff,extend_eq]
  apply forall_congr'
  intro j
  rw [← he j,now_eq cls hc cls' hd e he]

#print axioms leader_eq
#print axioms position_eq
#print axioms chief_range
#print axioms follower_iff
#print axioms extend_eq
#print axioms now_eq
#print axioms agree_eq
end Dasef.Shared
