import GrossReady
import Decode

/-! A central word has an offset on each cut. Count first and choose
the current blocks from the word only after the simultaneous tests. -/
noncomputable section
namespace Dasef.Central
open Finset Corner Words Chains Gross
open scoped Classical
variable {r K n : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
  (p : Prepared r K n T ε) (t : Fin r → Fin K)

def origin (j : Fin r) :=
  Fibre.initial p.s.start j + (t j).val * length T K n

def inside (x : Word n r) : Prop :=
  ∃ l : Fin r → ℕ, (∀ j, l j ≤ length T K n - 1) ∧
  ∀ j, Fibre.initial (Layers.tally x) j = origin p t j + l j

def eligible (x : Word n r) : Prop := x ∉ exceptions p.s ∧ inside p t x

def fit (x : Word n r) (j : Fin r) (b : Band) : Prop :=
  b.w = length T K n - 1 ∧
  (blockSize r (buckets K) n ≤ 4*(r+1)*b.f ∧ b.f ≤ 4*b.k) ∧
  4*(b.k+b.w) ≤ 3*b.f ∧
  ∃ l : ℕ, Fibre.initial (Layers.tally x) j = origin p t j + l ∧
    Safe.observed p.s.reg x (Decode.rule p.s.reg x j) (left j) = b.k+l

theorem pair_card (x : Word n r) (j : Fin r) (s : Finset (Fin n)) :
    ((s.filter fun k => x k = left j).card + (s.filter fun k => x k = right j).card) =
      (univ.filter fun k => k ∈ s ∧ (x k = left j ∨ x k = right j)).card := by
  have h : left j ≠ right j := by
    intro e
    have he := congrArg Fin.val e
    simp [left,right] at he
  rw [← card_union_of_disjoint (by
    refine disjoint_left.mpr ?_
    intro k ha hb
    exact h ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))]
  apply congrArg Finset.card
  ext k
  simp [and_or_left]

theorem bands (x : Word n r) (h : eligible p t x) (i : Fin r) :
    ∃ b : Band, b.f = (univ.filter fun k => k ∈ pool p.s.reg (Decode.rule p.s.reg x i) ∧
      (x k = left i ∨ x k = right i)).card ∧ fit p t x i b := by
  obtain ⟨l,hl,he⟩ := h.2
  let j := Decode.rule p.s.reg x i
  obtain ⟨b,hf,hw,hk,hb,ha,hu⟩ := Safe.current p.ready p.s.reg x j
    (p.s.pool_size j) ((regular p x h.1).2.2 j) (l i) (hl i)
  exact ⟨b,hf.trans (pair_card x i (pool p.s.reg j)),hw,⟨hb,ha⟩,hu,l i,he i,hk⟩

theorem unique {u : Fin r → Fin K} {x : Word n r} (h : inside p t x)
    (hu : inside p u x) (hl : 0 < length T K n) : t = u := by
  obtain ⟨l,h₁,e₁⟩ := h
  obtain ⟨m,h₂,e₂⟩ := hu
  funext j
  apply Fin.ext
  have hq := (e₁ j).symm.trans (e₂ j)
  unfold origin at hq
  have ha := h₁ j
  have hb := h₂ j
  rcases lt_trichotomy (t j).val (u j).val with hlt|he|hgt
  · have hh := Nat.mul_le_mul_right (length T K n) hlt
    rw [Nat.succ_mul] at hh
    omega
  · exact he
  · have hh := Nat.mul_le_mul_right (length T K n) hgt
    rw [Nat.succ_mul] at hh
    omega

#print axioms pair_card
#print axioms bands
#print axioms unique
end Dasef.Central
