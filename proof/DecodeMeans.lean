import MixAverage
import Selection

/-! Uniform product weights and changes in the order of finite averaging. -/
noncomputable section
namespace Dasef.Decode
open Finset Restriction PhysicalAverage
open scoped Classical

theorem mean_swap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  unfold mean
  simp only [← sum_div, div_div]
  rw [sum_comm, mul_comm (Fintype.card Y:ℝ)]

theorem mean_scale {X : Type} [Fintype X] (c : ℝ) (f : X → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

theorem regroup {U V X Y : Type} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (f : (U × V × X) → Y → ℝ) :
    mean (fun a : X × Y => mean (fun u => mean (fun v => f (u,v,a.1) a.2))) =
      mean (fun d => mean (f d)) := by
  rw [mean_swap (fun (a : X × Y) u => mean (fun v => f (u,v,a.1) a.2))]
  rw [← Packing.pairs (fun d => mean (f d))]
  apply congrArg mean
  funext u
  rw [mean_swap (fun (a : X × Y) v => f (u,v,a.1) a.2)]
  rw [← Packing.pairs (fun p : V × X => mean (f (u,p)))]
  apply congrArg mean
  funext v
  exact (Packing.pairs (fun p : X × Y => f (u,v,p.1) p.2)).symm

theorem uniform_product {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] (s : I → S) :
    Average.weight (fun _ => Selection.uniform) s = Mix.uniformWeight (I → S) s := by
  simp only [Average.weight, Selection.uniform, prod_const, card_univ,
    Mix.uniformWeight, Fintype.card_fun, Nat.cast_pow, inv_pow, one_div]

theorem uniform_sum {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] (f : (I → S) → ℝ) :
    mean f = ∑ s, Average.weight (fun _ => Selection.uniform) s * f s := by
  simp_rw [uniform_product]
  exact Mix.uniform_mean f

theorem uniform_total (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] :
    ∑ s : I → S, Average.weight (fun _ => Selection.uniform) s = 1 := by
  simp_rw [uniform_product]
  exact Mix.uniform_total (by infer_instance)

#print axioms mean_swap
#print axioms mean_scale
#print axioms regroup
#print axioms uniform_product
#print axioms uniform_sum
#print axioms uniform_total
end Dasef.Decode
