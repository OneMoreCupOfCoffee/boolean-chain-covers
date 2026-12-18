import CornerPhysical

/-! A fill may use any ranks, including those strictly between corners. -/
noncomputable section
namespace Dasef.Hull
open Finset Corner Words Chains Conditional

variable {r n : ℕ} {X J : Type} {S : J → Finset (Fin n)} {B : X → Fin r → Band}

theorem ranks_row (i : Fin r) {f : ℕ} (p : Finset (Fin f)) :
    (∑ k, ranks (chooseLetter i p k)) =
    (∑ _ : Fin f, ranks (right i)) + p.card • Pi.single i 1 := by
  calc
    _ = ∑ k : Fin f, (ranks (right i) + if k ∈ p then Pi.single i 1 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ p <;> simp [chooseLetter,hk,ranks_step]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const]

theorem fill_ranks (d : Frame B S) (a : X) (p : ∀ i, Finset (Fin (B a i).f)) :
    Fibre.initial (Layers.tally (d.fill a p)) =
      Fibre.initial (Layers.tally (d.base a)) + (fun i => (p i).card) := by
  rw [Frame.cumulative,Frame.cumulative,← Equiv.sum_comp (d.atSite a).symm,
    ← Equiv.sum_comp (d.atSite a).symm (fun x => ranks (d.base a x))]
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Frame.base,d.on_free,d.on_fixed,
    ranks_row]
  rw [sum_add_distrib,add_right_comm]
  congr 1
  funext i
  rw [Finset.sum_apply,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

#print axioms ranks_row
#print axioms fill_ranks
end Dasef.Hull
