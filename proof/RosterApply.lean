import RosterSelect
import RosterRate

/-! Endpoint control on a common sample space for every realized plan. -/
noncomputable section
namespace Dasef.Roster
open Filter Finset Layout Corner Realization Orient Words
open scoped Classical
variable {r K n w s : ℕ} {A : Type}

theorem endpoint (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r)
    (t : Fin r → Fin K) (l : Fin r → ℕ) (hl : ∀ i, l i ≤ w)
    (h : valid d t w l) {δ : ℝ} {ω : Entries (Fin n) (Corner.Group K) (Fin r) r s}
    (hp : Pass d.region d.target w δ ω) (fixed : Fin r → Fin s) (i : Index r K) :
    1 - δ ≤ ∑ z : Fin s, Selection.uniform z *
      (den d t w l h i * (seeded d t w l h
        (oriented d t w l h (orders d) fixed ω) i z).factor) :=
  hp ⟨⟨⟨d.block,d.cut,t⟩,fun j => ⟨l j,Nat.lt_succ_of_le (hl j)⟩⟩,h⟩ fixed i

theorem select (r K : ℕ) {T ε : ℝ} (ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} (reg : LayoutMap n r K A) (M : ℝ), 0 < M →
      (∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M) →
      ∃ (ω : Entries (Fin n) (Corner.Group K) (Fin r) r (Drift.seedCount n))
        (E : Finset (Word n r)), (E.card:ℝ) ≤ ε*M ∧
        ∀ x, x ∉ E → Pass reg x (length T K n - 1) (SeedDecay.deficit n) ω := by
  filter_upwards [decay r K (coefficient r K) ht he,eventually_gt_atTop 0] with n h hn
  intro A reg M hm hM
  have hs : 0 < Drift.seedCount n := Nat.ceil_pos.mpr (by positivity)
  have hd : 0 ≤ SeedDecay.deficit n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨ω,E,hE,hp⟩ := choose reg (length T K n - 1) hs hd hM
  exact ⟨ω,E,hE.trans (mul_le_mul_of_nonneg_right h hm.le),hp⟩

theorem inject {X : Type} [Fintype X] {E : Finset (Word n r)} {ε M : ℝ}
    (he : (E.card:ℝ) ≤ ε*M) (f : X → Word n r) (hf : Function.Injective f)
    (hb : ∀ x, f x ∈ E) : (Fintype.card X:ℝ) ≤ ε*M := by
  have h := card_le_card (show univ.image f ⊆ E from by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hb x)
  rw [card_image_of_injective _ hf,card_univ] at h
  exact (Nat.cast_le.mpr h).trans he

#print axioms endpoint
#print axioms select
#print axioms inject
end Dasef.Roster
