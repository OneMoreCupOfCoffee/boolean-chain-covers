import Restriction
import Selection

/-! A random order for each (physical block, cut, seed).
Store an independent ambient order at each entry, and only read the
relative order of the free sites. Each such test sees independent,
uniform orientations, even for an empty set of free sites. -/

noncomputable section
namespace Dasef.Orient
open Finset Selection Restriction

variable {Ω : Type} [LinearOrder Ω] {f : ℕ}

def below (e : Fin f ↪ Ω) (i : Fin f) := (univ.map e).filter (· < e i)

private theorem below_lt (e : Fin f ↪ Ω) (i : Fin f) : (below e i).card < f := by
  have hs : below e i ⊂ univ.map e := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h (mem_map.mpr ⟨i,mem_univ _,rfl⟩))).2
  simpa using card_lt_card hs

private theorem below_mono (e : Fin f ↪ Ω) (i j : Fin f) (h : e i < e j) :
    (below e i).card < (below e j).card := by
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_trans (mem_filter.mp ha).2 h⟩
  · intro hs
    exact lt_irrefl _ (mem_filter.mp (hs (show e i ∈ below e j from
      mem_filter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,h⟩))).2

def ranks (e : Fin f ↪ Ω) : Equiv.Perm (Fin f) :=
  Equiv.ofBijective (fun i => (⟨(below e i).card,below_lt e i⟩ : Fin f))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j he
      have eq : (below e i).card = (below e j).card := congrArg Fin.val he
      rcases lt_trichotomy (e i) (e j) with h|h|h
      · exact ((below_mono e i j h).ne eq).elim
      · exact e.injective h
      · exact ((below_mono e j i h).ne eq.symm).elim, rfl⟩)

theorem precompose (e : Fin f ↪ Ω) (τ : Equiv.Perm (Fin f)) :
    ranks (τ.toEmbedding.trans e) = τ.trans (ranks e) := by
  have he : univ.map (τ.toEmbedding.trans e) = univ.map e := by
    rw [← map_map, map_univ_equiv]
  ext i
  change (below _ i).card = (below e (τ i)).card
  rw [below, he]
  rfl

variable [Fintype Ω]

theorem average_ranks (e : Fin f ↪ Ω) (F : Equiv.Perm (Fin f) → ℝ) :
    mean (fun σ : Equiv.Perm Ω => F (ranks (e.trans σ.toEmbedding))) = mean F := by
  let _ : Nonempty (Fin f ↪ Ω) := ⟨e⟩
  refine (permutation_uniform e (fun m => F (ranks m))).trans ?_
  have hm (τ : Equiv.Perm (Fin f)) :
      mean (fun a : Fin f ↪ Ω => F (τ.trans (ranks a))) = mean (fun a : Fin f ↪ Ω => F (ranks a)) := by
    simp_rw [← precompose]
    exact mean_equiv (Equiv.embeddingCongr τ.symm (Equiv.refl Ω)) (fun a => F (ranks a))
  have hn (a : Fin f ↪ Ω) :
      mean (fun τ : Equiv.Perm (Fin f) => F (τ.trans (ranks a))) = mean F :=
    mean_equiv (Equiv.mulLeft (ranks a)) F
  have flip : mean (fun τ : Equiv.Perm (Fin f) =>
      mean (fun a : Fin f ↪ Ω => F (τ.trans (ranks a)))) =
      mean (fun a : Fin f ↪ Ω => mean (fun τ : Equiv.Perm (Fin f) => F (τ.trans (ranks a)))) := by
    unfold mean
    rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]
  simp only [hm, hn] at flip
  have hc {T : Type} [Fintype T] [Nonempty T] (x : ℝ) :
      mean (fun _ : T => x) = x := by
    have hs := Nat.cast_ne_zero (R := ℝ) |>.mpr (Fintype.card_pos (α := T)).ne'
    rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hs]
  simpa only [hc] using flip

variable {Key : Type} [Fintype Key] [DecidableEq Key] {n : ℕ}
abbrev Table (Key Ω : Type) (n : ℕ) := Fin n → Key → Equiv.Perm Ω

def observe (key : Key) (e : Fin f ↪ Ω) (u : Table Key Ω n) (s : Fin n) :=
  ranks (e.trans (u s key).toEmbedding)

theorem read_key (key : Key) (F : Equiv.Perm Ω → ℝ) :
    mean (fun a : Key → Equiv.Perm Ω => F (a key)) = mean F := by
  let T := {k // k ≠ key} → Equiv.Perm Ω
  have hn : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine (mean_equiv (Equiv.funSplitAt key (Equiv.Perm Ω)) (fun a => F a.1)).trans ?_
  change mean (fun a : Equiv.Perm Ω × T => F a.1) = _
  rw [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mean]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm (Fintype.card (Equiv.Perm Ω) : ℝ), mul_div_mul_left _ _ hn]

theorem iid {B C : Type} [Fintype B] [Fintype C] [DecidableEq C]
    (q : B → C) (hq : ∀ F : C → ℝ, mean (fun x => F (q x)) = mean F) :
    Marginal Selection.uniform (fun u : Fin n → B => fun s => q (u s)) Selection.uniform := by
  classical
  intro a
  let H := fun s (u : B) => if q u = a s then (1 : ℝ) else 0
  have hh (s) : mean (H s) = Selection.uniform (a s) :=
    (hq (fun x => if x = a s then 1 else 0)).trans (mean_point _)
  have hp (u : Fin n → B) :
      (if (fun s => q (u s)) = a then (1 : ℝ) else 0) = ∏ s, H s (u s) := by
    simp only [H, funext_iff, Fintype.prod_ite_zero, prod_const_one]
  have result := independent H
  simp only [← hp, hh] at result
  rw [mean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at result
  unfold Selection.uniform
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  refine Eq.trans ?_ result
  congr 2
  apply congrArg Finset.card
  exact congrArg (fun t => @Finset.filter _ (fun u : Fin n → B => (fun s => q (u s)) = a) t univ)
    (Subsingleton.elim _ _)

theorem product_law (key : Key) (e : Fin f ↪ Ω) :
    Marginal Selection.uniform (observe (n := n) key e) Selection.uniform := by
  refine iid (fun u : Key → Equiv.Perm Ω => ranks (e.trans (u key).toEmbedding)) ?_
  exact fun F => (read_key key (fun σ => F (ranks (e.trans σ.toEmbedding)))).trans
    (average_ranks e F)

#print axioms iid
#print axioms precompose
#print axioms average_ranks
#print axioms read_key
#print axioms product_law
end Dasef.Orient
