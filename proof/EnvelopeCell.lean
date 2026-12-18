import EnvelopeDef

/-! The earlier likelihood exclusions on physical skeletons are charged
to the same word space as the current exclusions. -/
noncomputable section
namespace Dasef.Envelope
open Finset Corner Words Conditional Chains Real
open scoped Classical
variable {r K n : ℕ} {T : ℝ} {Z : Type}

structure Cell (reg : LayoutMap n r K Z) (T : ℝ) (t : Fin r → Fin K) (M : ℝ) where
  X : Type
  [finite : Fintype X]
  B : X → Fin r → Band
  d : Frame B (pool reg)
  L : d.Labeling
  cut : ∀ a i, (d.block a i).2 = i
  width : ∀ a i, (B a i).w = length T K n - 1
  safe : ∀ a i, blockSize r (buckets K) n ≤ 4*(r+1)*(B a i).f ∧
      (B a i).f ≤ 4*(B a i).k
  m : Face r → Letter r → ℕ
  total : ∀ c, ∑ i, m c i = n
  starts : ∀ c j, Fibre.initial (m c) j =
    ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ +
      (t j).val*length T K n + offset T K n c j
  base : ∀ a j, Fibre.initial (Layers.tally (d.base a)) j + (B a j).k =
    Fibre.initial (m (first r)) j
  ceiling : ∀ c, (Nat.multinomial univ (m c) : ℝ) ≤ M

attribute [local instance] Cell.finite
variable {reg : LayoutMap n r K Z} {t : Fin r → Fin K} {M p : ℝ}

def charge (s : Cell reg T t M) (start : Letter r → ℕ) :=
  bill s.B (fun a => likelihood reg t (length T K n - 1)
    (s.d.groups a) (s.d.base a) < threshold K start (s.m (first r))) (theta K)

theorem cell_bound (hr : 0 < r) (ht : 0 ≤ T) (h : Ready r K n T)
    (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n)
    (hu : Uniform r K n T p) (hp : 0 ≤ p)
    (s : Cell reg T t M) {start : Letter r → ℕ} (hs : baseAt T n start) :
    charge s start ≤ perCell r K M p ((r:ℝ)^2 * (buckets K:ℝ)) := by
  have hrank : Buffer.ranksAt T n t (s.m (first r)) := by
    intro j
    simpa only [first,offset,Bool.false_eq_true,↓reduceIte,add_zero] using s.starts (first r) j
  refine application hr ht h reg t s.B s.d s.L hsize s.cut s.width s.safe
    s.m s.total s.starts s.base s.ceiling ?_
  intro g
  exact (hu reg hsize t g _ start (s.total (first r)) hrank hs).trans
    (mul_le_mul_of_nonneg_right (s.ceiling (first r)) hp)

#print axioms cell_bound
end Dasef.Envelope
