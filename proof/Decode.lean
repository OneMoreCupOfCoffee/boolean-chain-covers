import DecodeHash

/-! Assign distinct subblocks using the least cut of each group.
The same rule is recovered from the observed hashes and from every
conditional schedule at the current bands. -/
noncomputable section
namespace Dasef.Decode
open Finset Corner Layout Schedule
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)]
  (reg : LayoutMap n r K (Alphabet r K n)) (x : Word n r)

def rule (j : Fin r) : Query r K :=
  let g := group reg x
  ((g j, perm reg x (leader (classes g) (onto g) (classes g j)) (position (classes g) j)), j)

theorem cut (j : Fin r) : (rule reg x j).2 = j := rfl

theorem group_id (j : Fin r) : (rule reg x j).1.1 = group reg x j := rfl

theorem injective : Function.Injective (fun i => (rule reg x i).1) := by
  intro i j h
  let g := group reg x
  have hg := congrArg Prod.fst h
  change g i = g j at hg
  have hc : classes g i = classes g j := Subtype.ext hg
  have hp : perm reg x (leader (classes g) (onto g) (classes g i)) (position (classes g) i) =
      perm reg x (leader (classes g) (onto g) (classes g j)) (position (classes g) j) :=
    congrArg Prod.snd h
  rw [hc] at hp
  exact position_inj (classes g) hc ((perm reg x _).injective hp)

theorem stable (y : Word n r)
    (h : ∀ i, (∀ j, i ∉ pool reg j) → x i = y i) :
    rule reg x = rule reg y := by
  funext i
  unfold rule group perm
  rw [hash_stable reg x y h]

theorem seed_stable (y : Word n r)
    (h : ∀ i, (∀ j, i ∉ pool reg j) → x i = y i) :
    seed reg x = seed reg y := by
  funext i
  unfold seed
  rw [hash_stable reg x y h]

theorem first_eq {G C : Type} (g : Fin r → G) (cls : Fin r → C)
    (hc : Function.Surjective cls) (j : Fin r)
    (hh : ∀ k, cls k = cls j ↔ g k = g j) :
    History.first g j = leader cls hc (cls j) := by
  apply le_antisymm
  · exact min'_le (univ.filter fun k => g k = g j) _
      (mem_filter.mpr ⟨mem_univ _,(hh _).mp (leader_class cls hc _)⟩)
  · have hf : g (History.first g j) = g j :=
      (mem_filter.mp (min'_mem (univ.filter fun k => g k = g j)
        ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).2
    exact min'_le (univ.filter fun k => cls k = cls j) _
      (mem_filter.mpr ⟨mem_univ _,(hh _).mpr hf⟩)

theorem readout (j : Fin r) :
    History.readout (codec r K n) (hash reg x) j =
      ((rule reg x j).1,seed reg x j) := by
  let g := group reg x
  have he : History.first g j = leader (classes g) (onto g) (classes g j) := by
    have hh (k : Fin r) : classes g k = classes g j ↔ g k = g j :=
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    exact first_eq g (classes g) (onto g) j hh
  have hp : position g j = position (classes g) j := by
    apply Fin.ext
    change (before g j).card = (before (classes g) j).card
    apply congrArg Finset.card
    ext k
    simp [before,classes,Subtype.ext_iff]
  change ((g j,perm reg x (History.first g j) (position g j)),seed reg x j) = _
  rw [he,hp]
  rfl

theorem present (t : Fin r → Fin K)
    (a : Mix.State (classes (group reg x)) (onto (group reg x)) t (ids (group reg x)))
    (j : Fin r) :
    (Mix.plans (classes (group reg x)) (onto (group reg x)) t (ids (group reg x))
        reg x (perm reg x) a).block (j,t j) = (rule reg x j).1 := by
  rw [Mix.present]
  rfl

#print axioms cut
#print axioms group_id
#print axioms injective
#print axioms stable
#print axioms seed_stable
#print axioms first_eq
#print axioms readout
#print axioms present
end Dasef.Decode
