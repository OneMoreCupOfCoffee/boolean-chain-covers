import DecodeMask
import DecodeMeans

/-! The test can see the entire conditional draw jointly. Its masked
mean over the full product is the exact price times its conditional mean. -/
noncomputable section
namespace Dasef.Decode
open Finset Layout Realization PhysicalAverage Restriction
open scoped Classical
attribute [local instance] Mix.activeFinite Mix.moveFinite

variable {r K : ℕ} {C G S : Type} [Fintype C] [Fintype G] [DecidableEq G]
  [Fintype S] [DecidableEq S]
  (cls : Fin r → C) (hc : Function.Surjective cls) (t : Fin r → Fin K)
  (pinned : C ↪ G) (rest : Fin r → Equiv.Perm (Fin r) × S)

theorem masked_mean (F : Mix.State cls hc t pinned → Seeds r K S → ℝ) :
    mean (masked cls hc t pinned rest F) =
      Mix.price C G (Equiv.Perm (Fin r) × S) r K *
        mean (fun d => mean (F d)) := by
  have he (e : Extra r K S) :
      mean (fun z => masked cls hc t pinned rest F (e,z)) =
      Mix.price C G (Equiv.Perm (Fin r) × S) r K *
        mean (fun u : Mix.Active cls hc t =>
          mean (fun b => F (u,b,e.1) e.2)) := by
    refine (Mix.full_average pinned rest cls hc t (liftTest cls hc t pinned F e)).trans ?_
    have hl (u : Mix.Active cls hc t) :
        liftTest cls hc t pinned F e u.val = fun b => F (u,b,e.1) e.2 := by
      funext b
      rw [liftTest,dite_eq_left u.property]
    simp_rw [hl]
  rw [← Packing.pairs (masked cls hc t pinned rest F)]
  simp_rw [he]
  rw [mean_scale,regroup]

theorem masked_sum (F : Mix.State cls hc t pinned → Seeds r K S → ℝ) :
    mean (masked cls hc t pinned rest F) =
      Mix.price C G (Equiv.Perm (Fin r) × S) r K *
        ∑ a, Mix.uniformWeight (Mix.State cls hc t pinned) a *
          ∑ s, Average.weight (fun _ => Selection.uniform) s * F a s := by
  rw [masked_mean, Mix.uniform_mean]
  simp_rw [uniform_sum]

omit [Fintype S] [DecidableEq S] in
include pinned in
theorem draws_nonempty [Nonempty S] (hB : r*K ≤ Fintype.card G) :
    Nonempty (Draw cls hc t G S) := by
  obtain ⟨b⟩ := Mix.room cls hc t pinned hB
  obtain ⟨a⟩ := Mix.exists_active cls hc t
  obtain ⟨z⟩ := ‹Nonempty S›
  exact ⟨((fun _ => Equiv.refl _,fun _ => z),a.val,Pinned.extend pinned b,
    fun _ => (Equiv.refl _,z))⟩

#print axioms masked_mean
#print axioms masked_sum
#print axioms draws_nonempty
end Dasef.Decode
