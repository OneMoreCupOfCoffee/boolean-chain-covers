import FibreRows
import WordExperiment

/-! Physical observations coincide with a layer and its marked row sums
after one fixed relabeling of sites. -/
noncomputable section
namespace Dasef.Fibre
open Finset Layers Words Layout BandShift Realization
open scoped Classical
variable {r : ℕ} (s : Option (Fin r) → ℕ)

def cumulative (m : Letter r → ℕ) (t : ℕ) := ∑ c ∈ univ.filter (fun c : Letter r => c.val < t), m c

theorem cumulative_step (m : Letter r → ℕ) (i : Letter r) :
    cumulative m (i.val + 1) = m i + cumulative m i.val := by
  have h : (univ.filter fun c : Letter r => c.val < i.val + 1) =
      insert i (univ.filter fun c : Letter r => c.val < i.val) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [cumulative, cumulative, h, sum_insert (by simp)]

def initial (m : Letter r → ℕ) (j : Fin r) := ∑ c ∈ cut (some j), m c

theorem initial_unique {m n : Letter r → ℕ}
    (ht : ∑ c, m c = ∑ c, n c) (he : initial m = initial n) : m = n := by
  have hp (t : ℕ) : cumulative m t = cumulative n t := by
    cases t with
    | zero => simp [cumulative]
    | succ j =>
      by_cases hj : j < r
      · simpa only [initial, cut, cumulative, Nat.lt_succ_iff] using congrFun he ⟨j,hj⟩
      · have h : (univ.filter fun c : Letter r => c.val < j+1) = univ :=
          filter_true_of_mem fun c _ => by omega
        rw [cumulative, cumulative, h]
        exact ht
  funext i
  have hx := hp (i.val + 1)
  rw [cumulative_step, cumulative_step, hp i.val] at hx
  exact Nat.add_right_cancel hx

variable {A : Type} [AddCommGroup A]
    (ρ : ∀ j, Fin (s (some j)) → A)

def tag : Sites s → Option (Fin r × A)
  | ⟨none,_⟩ => none
  | ⟨some j,i⟩ => some (j,ρ j i)

theorem observe (w : Word s) :
    (∑ x, contribution (tag s ρ x) (w x)) = (initial (Layers.tally w), marker s ρ w) := by
  apply Prod.ext
  · funext j
    simp only [Prod.fst_sum, Finset.sum_apply, contribution, ranks, ← sum_filter,
      sum_const, smul_eq_mul, mul_one, initial]
    simp only [Layers.tally, Fintype.card_subtype]
    rw [sum_card_fiberwise_eq_card_filter]
    simp [cut]
  · funext j
    rw [Prod.snd_sum, Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_option]
    simp only [tag, contribution, Pi.zero_apply, sum_const_zero, zero_add]
    rw [sum_eq_single j]
    · simp [marker, Conditional.sites, cut, sum_filter, ite_apply]
    · intro i _ hij
      simp [ite_apply, Pi.single_eq_of_ne (Ne.symm hij)]
    · simp

variable {Ω G R : Type} [Fintype Ω] {K : ℕ} [NeZero K]
  (d : Plan Ω (Index r K) G R A r)
  (H : Fin r → Fin K → A)

omit [NeZero K] in
theorem relabel (e : Sites s ≃ Ω) (he : ∀ x, d.residue (e x) = tag s ρ x)
    (w : Ω → Letter r) :
    (∑ x, contribution (d.residue x) (w x)) =
      (initial (Layers.tally (w ∘ e)), marker s ρ (w ∘ e)) := by
  rw [← observe, ← Equiv.sum_comp e (fun x => contribution (d.residue x) (w x))]
  simp only [he, Function.comp_apply]

theorem physical [DecidableEq A] (e : Sites s ≃ Ω) (he : ∀ x, d.residue (e x) = tag s ρ x)
    (m : Letter r → ℕ) (hm : ∑ c, m c = ∑ b, s b) :
    (fibre d H (initial m)).card =
    (MarkerTuple.slice (words (Sites s) m) (marker s ρ) (fun j => H j 0)).card := by
  have hiff (u : Ω → Letter r) : u ∈ fibre d H (initial m) ↔
      u ∘ e ∈ MarkerTuple.slice (words (Sites s) m) (marker s ρ) (fun j => H j 0) := by
    simp only [fibre, mem_filter, mem_univ, true_and, relabel s ρ d e he,
      start, Prod.mk.injEq, MarkerTuple.slice, mem_words]
    refine and_congr_left fun _ => ⟨initial_unique ?_, fun h => congrArg initial h⟩
    rw [tally_total, hm]
    simp only [Sites, Fintype.card_sigma, Fintype.card_fin]
  refine card_bij' (fun u _ => u ∘ e) (fun v _ => v ∘ e.symm)
    (fun u hu => (hiff u).mp hu) ?_ ?_ ?_
  · intro v hv
    rw [hiff]
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hv
  · intro u _
    funext x
    simp
  · intro v _
    funext x
    simp

#print axioms cumulative_step
#print axioms initial_unique
#print axioms observe
#print axioms relabel
#print axioms physical
end Dasef.Fibre
