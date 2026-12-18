import Balance
import CornerGroup

/-! A family of nested sets covering the strict internal flags must have
at least the balanced multinomial many members. Maximality is unnecessary. -/
noncomputable section
namespace Dasef.Balance
open Finset Words Corner
open scoped Classical

variable {n r : ℕ}

def flag (x : Word n r) (j : Fin r) : Finset (Fin n) :=
  Conditional.sites (Fibre.cut (some j)) x

theorem mem_flag (x : Word n r) (j : Fin r) (k : Fin n) :
    k ∈ flag x j ↔ (x k).val ≤ j.val := by
  simp [flag,Conditional.sites,Fibre.cut]

theorem card_flag (x : Word n r) (j : Fin r) :
    (flag x j).card = Fibre.initial (Layers.tally x) j :=
  Conditional.sites_card _ _

theorem flag_injective : Function.Injective (flag (r := r) (n := n)) := by
  intro x y h
  have le (u v : Word n r) (e : flag u = flag v) (k : Fin n) : (u k).val ≤ (v k).val := by
    by_contra! hgt
    let j : Fin r := ⟨(v k).val,by have := (u k).isLt; omega⟩
    have ha : k ∈ flag v j := (mem_flag v j k).mpr le_rfl
    rw [← e] at ha
    exact hgt.not_ge ((mem_flag u j k).mp ha)
  funext k
  exact Fin.ext (Nat.le_antisymm (le x y h k) (le y x h.symm k))

theorem internal (x : Word n r) (hp : ∀ c, 0 < Layers.tally x c) :
    StrictMono (flag x) ∧ ∀ i, (flag x i).Nonempty ∧ flag x i ≠ univ := by
  have hit (c : Letter r) : ∃ k, x k = c := by
    have h := hp c
    rw [Layers.tally,Fintype.card_subtype] at h
    obtain ⟨k,hk⟩ := card_pos.mp h
    exact ⟨k,(mem_filter.mp hk).2⟩
  constructor
  · intro i j hij
    show flag x i ⊂ flag x j
    refine ⟨fun k hk => (mem_flag x j k).mpr (((mem_flag x i k).mp hk).trans hij.le),?_⟩
    intro hsub
    obtain ⟨k,hk⟩ := hit (left j)
    have hj : k ∈ flag x j := (mem_flag x j k).mpr (by rw [hk]; exact le_rfl)
    have hi := (mem_flag x i k).mp (hsub hj)
    rw [hk] at hi
    exact hij.not_ge hi
  · intro i
    obtain ⟨k,hk⟩ := hit (left i)
    refine ⟨⟨k,(mem_flag x i k).mpr (by rw [hk]; exact le_rfl)⟩,?_⟩
    intro he
    obtain ⟨l,hl⟩ := hit (right i)
    have hi := (mem_flag x i l).mp (by rw [he]; exact mem_univ _)
    rw [hl] at hi
    exact (Nat.not_succ_le_self i.val) hi

def nested (C : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a

theorem one_per_layer {C : Finset (Finset (Fin n))} (hc : nested C)
    (x y : Word n r) (ht : Layers.tally x = Layers.tally y)
    (hx : ∀ i, flag x i ∈ C) (hy : ∀ i, flag y i ∈ C) : x = y := by
  apply flag_injective
  funext i
  have he : (flag x i).card = (flag y i).card := by rw [card_flag,card_flag,ht]
  rcases hc _ (hx i) _ (hy i) with h|h
  · exact eq_of_subset_of_card_le h he.ge
  · exact (eq_of_subset_of_card_le h he.le).symm

theorem lower_bound (hn : r+1 ≤ n)
    (F : Finset (Finset (Finset (Fin n)))) (hF : ∀ C ∈ F, nested C)
    (cover : ∀ f : Fin r → Finset (Fin n), StrictMono f →
      (∀ i, (f i).Nonempty ∧ f i ≠ univ) → ∃ C ∈ F, ∀ i, f i ∈ C) :
    coefficient r n ≤ F.card := by
  obtain ⟨m,hm,he⟩ := (maximum r n).2.2
  have hv : Nat.multinomial univ m = coefficient r n := by exact_mod_cast he
  let W := Layers.words (Fin n) m
  have ht (x : W) : Layers.tally x.val = m := (Layers.mem_words m _).mp x.property
  have assign (x : W) : ∃ C ∈ F, ∀ i, flag x.val i ∈ C := by
    have hw := internal x.val (by rw [ht]; exact positive_parts m hm hv hn)
    exact cover _ hw.1 hw.2
  let pick : ↥W → ↥F := fun x => ⟨(assign x).choose,(assign x).choose_spec.1⟩
  have hp (x : W) : ∀ i, flag x.val i ∈ (pick x).val := (assign x).choose_spec.2
  have hi : Function.Injective pick := by
    intro x y e
    exact Subtype.ext (one_per_layer (hF _ (pick y).property) x.val y.val
      ((ht x).trans (ht y).symm) (by rw [← e]; exact hp x) (hp y))
  have h := Fintype.card_le_of_injective pick hi
  rw [Fintype.card_coe,Fintype.card_coe] at h
  have hw : W.card = Nat.multinomial univ m :=
    Layers.words_card m (by rw [Fintype.card_fin]; exact hm)
  exact (hw.trans hv).symm.le.trans h

#print axioms mem_flag
#print axioms card_flag
#print axioms flag_injective
#print axioms internal
#print axioms one_per_layer
#print axioms lower_bound
end Dasef.Balance
