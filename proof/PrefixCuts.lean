import CornerPhysical

/-! Nested physical cuts of two fillings of the same frame. Only the
active coordinates at the queried cut affect its prefix membership. -/
noncomputable section
namespace Dasef.Prefix
open Finset Corner Words Chains
variable {n r : ℕ}

def cut (x : Word n r) (i : Fin r) :=
  Conditional.sites (Fibre.cut (some i)) x

theorem mem_cut (x : Word n r) (i : Fin r) (u : Fin n) :
    u ∈ cut x i ↔ (x u).val ≤ i.val := by
  simp [cut,Conditional.sites,Fibre.cut]

theorem cut_size (x : Word n r) (i : Fin r) :
    (cut x i).card = Fibre.initial (Layers.tally x) i :=
  Conditional.sites_card _ _

variable {X J : Type} {B : X → Fin r → Band} {S : J → Finset (Fin n)}
    (d : Frame B S) (a : X) (p q : ∀ i, Finset (Fin (B a i).f))

theorem letter_step (u : Fin n) :
    (d.fill a q u).val ≤ (d.fill a p u).val + 1 := by
  obtain ⟨⟨j,k⟩|z,rfl⟩ := (d.atSite a).symm.surjective u
  · rw [d.on_free,d.on_free]
    unfold chooseLetter
    split_ifs <;> simp [left,right]
    omega
  · rw [d.on_fixed,d.on_fixed]
    omega

theorem earlier {i j : Fin r} (hij : i < j) :
    cut (d.fill a p) i ⊆ cut (d.fill a q) j := by
  intro u hu
  rw [mem_cut] at hu ⊢
  have := letter_step d a p q u
  omega

theorem same_cut (i : Fin r) (hpq : p i ⊆ q i) :
    cut (d.fill a p) i ⊆ cut (d.fill a q) i := by
  intro u hu
  rw [mem_cut] at hu ⊢
  obtain ⟨⟨j,k⟩|z,rfl⟩ := (d.atSite a).symm.surjective u
  · rw [d.on_free] at hu ⊢
    by_cases he : j = i
    · subst j
      have hk : k ∈ p i := by
        by_contra h
        simp [chooseLetter,h,right] at hu
      simp [chooseLetter,hpq hk,left]
    · have hj : j.val ≤ i.val := by
        unfold chooseLetter at hu
        split at hu <;> simp [left,right] at hu <;> omega
      have hj' : j.val+1 ≤ i.val := by omega
      unfold chooseLetter
      split <;> simp [left,right,hj,hj']
  · rw [d.on_fixed] at hu ⊢
    exact hu

theorem comparable (h : ∀ i, p i ⊆ q i ∨ q i ⊆ p i) (i j : Fin r) :
    cut (d.fill a p) i ⊆ cut (d.fill a q) j ∨
      cut (d.fill a q) j ⊆ cut (d.fill a p) i := by
  rcases lt_trichotomy i j with he|he|he
  · exact Or.inl (earlier d a p q he)
  · subst j
    exact (h i).imp (same_cut d a p q i) (same_cut d a q p i)
  · exact Or.inr (earlier d a q p he)

#print axioms mem_cut
#print axioms cut_size
#print axioms letter_step
#print axioms earlier
#print axioms same_cut
#print axioms comparable
end Dasef.Prefix
