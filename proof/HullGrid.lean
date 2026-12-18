import CentralWord
import HullGridSize

/-! The tested half-open central box has a unique grid cell and offset
vector. This uses positive length, including the case of singleton cells. -/
noncomputable section
namespace Dasef.Central
open Corner Gross

variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  (p : Prepared r K n T ε) (x : Word n r)

def GridWord : Prop := ∀ j,
  Fibre.initial p.s.start j ≤ Fibre.initial (Layers.tally x) j ∧
  Fibre.initial (Layers.tally x) j < Fibre.initial p.s.start j + K * length T K n

theorem grid_iff (hl : 0 < length T K n) :
    GridWord p x ↔ ∃ t, inside p t x := by
  constructor
  · intro h
    have ha (j : Fin r) := split_rank hl (h j)
    let t := fun j => (ha j).choose
    let l := fun j => (ha j).choose_spec.choose
    exact ⟨t,l,fun j => (ha j).choose_spec.choose_spec.1,
      fun j => (ha j).choose_spec.choose_spec.2⟩
  · rintro ⟨t,l,ha,he⟩ j
    exact join_rank hl (t j) (ha j) (he j)

theorem grid_unique (hl : 0 < length T K n) :
    GridWord p x ↔ ∃! y : (Fin r → Fin K) × (Fin r → ℕ),
      (∀ j, y.2 j ≤ length T K n - 1) ∧
      ∀ j, Fibre.initial (Layers.tally x) j = origin p y.1 j + y.2 j := by
  rw [grid_iff p x hl]
  constructor
  · rintro ⟨t,l,ha,he⟩
    refine ⟨(t,l),⟨ha,he⟩,?_⟩
    rintro ⟨u,m⟩ ⟨hb,hf⟩
    have ht : u = t := unique p u (x := x) ⟨m,hb,hf⟩ ⟨l,ha,he⟩ hl
    subst u
    exact Prod.ext rfl (funext fun j => Nat.add_left_cancel ((hf j).symm.trans (he j)))
  · rintro ⟨⟨t,l⟩,⟨ha,he⟩,_⟩
    exact ⟨t,l,ha,he⟩

theorem grid_eligible (hl : 0 < length T K n) :
    GridWord p x ∧ x ∉ exceptions p.s ↔ ∃! t, eligible p t x := by
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨t,ht⟩ := (grid_iff p x hl).mp h
    exact ⟨t,⟨hx,ht⟩,fun u hu => unique p u hu.2 ht hl⟩
  · rintro ⟨t,ht,_⟩
    exact ⟨(grid_iff p x hl).mpr ⟨t,ht.2⟩,ht.1⟩

#print axioms grid_iff
#print axioms grid_unique
#print axioms grid_eligible
end Dasef.Central
