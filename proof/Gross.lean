import GrossRate
import GrossSize
import Sample
import SafeCounts
import LayerCeiling

/-! Count exceptional unrestricted words before taking any marker-
dependent choices of blocks. This comparison has no plan factor. -/
noncomputable section
namespace Dasef.Gross
open Filter Finset Corner Words Layout Drift SeedDecay
open scoped Classical
variable {r K n : ℕ} {A : Type}

def succeeds (reg : LayoutMap n r K A) (x : Word n r) :=
  ∀ j, Safe.good (row reg j) x

def bad (reg : LayoutMap n r K A) := univ.filter fun x : Word n r => ¬ succeeds reg x

theorem passes {reg : LayoutMap n r K A} {x : Word n r} (h : x ∉ bad reg) :
    succeeds reg x := by
  by_contra he
  exact h (mem_filter.mpr ⟨mem_univ _,he⟩)

variable [Fintype A]

theorem count (reg : LayoutMap n r K A)
    (hx : 0 < scale n) (hrows : ∀ j, scale n ^ 3 ≤ ((row reg j).card:ℝ))
    {M : ℝ} (hm : 0 < M)
    (hM : ∀ m : Letter r → ℕ, (∑ c, m c = n) → (Nat.multinomial univ m : ℝ) ≤ M) :
    ((bad reg).card:ℝ) ≤ cost r n * M := by
  let q : ℝ := (r:ℝ)+1
  let J := Key r K A × Letter r
  let miss (j : J) := univ.filter fun x : Word n r =>
    (((row reg j.1).filter fun k => x k = j.2).card:ℝ) <
      (1-1/scale n)*(row reg j.1).card/q
  have hsub : bad reg ⊆ univ.biUnion miss := by
    intro x he
    have hn := (mem_filter.mp he).2
    unfold succeeds Safe.good at hn
    push Not at hn
    obtain ⟨j,i,hi⟩ := hn
    exact mem_biUnion.mpr ⟨(j,i),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hcnt : ((bad reg).card:ℝ) ≤ ∑ j : J, ((miss j).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
  have hc : (Fintype.card J:ℝ) ≤ n*q := by
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (few reg hx hrows)) (by positivity)
  have hq : 0 < q := by unfold q; positivity
  have hp : 0 ≤ SeedDecay.envelope q n := (Real.exp_pos _).le
  have he (j : J) :
      ((miss j).card:ℝ) ≤ (((n:ℝ)+1)^(r+1)*M) * SeedDecay.envelope q n :=
    (Sample.small (row reg j.1) j.2 (show 0 ≤ 1/scale n by positivity)).trans
      (mul_le_mul (LayerCeiling.word_bound hM) (rate hq hx (hrows j.1))
        (Real.exp_pos _).le (by positivity))
  refine (hcnt.trans (sum_le_sum (fun i _ => he i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hp)).trans_eq ?_
  unfold cost q
  ring

#print axioms passes
#print axioms count
end Dasef.Gross
