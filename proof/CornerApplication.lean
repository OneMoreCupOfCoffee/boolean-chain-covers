import CornerReady
import CornerGroup

/-! Cost of the current and earlier likelihood exclusions together.
The only input probability bound concerns the earlier statistic on
unconditioned words at the band starts. -/
noncomputable section
namespace Dasef.Corner
open Finset Real Words Conditional Chains
open scoped Classical
variable {r K n : ℕ} {T : ℝ} {A X : Type} [Fintype X]

def offset (T : ℝ) (K n : ℕ) (c : Face r) (j : Fin r) : ℕ :=
  if c j then length T K n - 1 else 0

def first (r : ℕ) : Face r := fun _ => false

set_option maxHeartbeats 900000 in
theorem application (hr : 1 ≤ r) (hT : 0 ≤ T) (H : Ready r K n T)
    (reg : LayoutMap n r K A) (t : Fin r → Fin K)
    (B : X → Fin r → Band) (d : Frame B (pool reg)) (L : d.Labeling)
    (hsize : ∀ j, (pool reg j).card = blockSize r (buckets K) n)
    (hcut : ∀ a i, (d.block a i).2 = i)
    (hw : ∀ a i, (B a i).w = length T K n - 1)
    (hsafe : ∀ a i, blockSize r (buckets K) n ≤ 4*(r+1)*(B a i).f ∧
      (B a i).f ≤ 4*(B a i).k)
    (m : Face r → Letter r → ℕ)
    (hm : ∀ c, ∑ i, m c i = n)
    (hstarts : ∀ c j, Fibre.initial (m c) j =
      ⌊((j.val+1:ℝ)*((n:ℝ)/(r+1))) - T*√(n:ℝ)⌋₊ +
        (t j).val*length T K n + offset T K n c j)
    (hbase : ∀ a j, Fibre.initial (Layers.tally (d.base a)) j + (B a j).k =
      Fibre.initial (m (first r)) j)
    {M p threshold : ℝ}
    (hM : ∀ c, (Nat.multinomial univ (m c) : ℝ) ≤ M)
    (hp : ∀ g, (∑ w : Row n (m (first r)),
      if likelihood reg t (length T K n - 1) g w.1 < threshold then (1:ℝ) else 0) ≤ M*p) :
    bill B (fun a => likelihood reg t (length T K n - 1) (d.groups a) (d.base a)
      < threshold) (theta K) ≤ perCell r K M p ((r:ℝ)^2 * (buckets K:ℝ)) := by
  let s := blockSize r (buckets K) n
  have hcen (c : Face r) := central hr hT H (m c) (hm c) t (offset T K n c)
    (fun j => by unfold offset; split <;> omega) (hstarts c)
  have hmatch (c : Face r) (a : X) :
      Fibre.initial (Layers.tally (d.base a)) + (fun i => rank (B a i) (c i)) =
        Fibre.initial (m c) := by
    funext i
    have hb := hbase a i
    rw [hstarts] at hb
    simp only [first,offset,Bool.false_eq_true,↓reduceIte,add_zero] at hb
    rw [Pi.add_apply, hstarts]
    simp only [rank,hw,offset]
    split <;> omega
  let x : Query r K → Letter r := fun j => left j.2
  let y : Query r K → Letter r := fun j => right j.2
  have hu : 0 < √(s:ℝ) := lt_of_lt_of_le (by norm_num) H.grows
  have hv : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr H.hn)
  have huv : √(s:ℝ) ≤ √(n:ℝ) := by
    apply Real.sqrt_le_sqrt
    have he : 2*((r:ℝ)+1)*s ≤ n := H.small
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)) he
  have hz (a : X) (i : Fin r) : (s:ℝ) ≤ 16*((r:ℝ)+1)*((B a i).k+1) := by
    have he : s ≤ 4*(r+1)*(4*(B a i).k) :=
      (hsafe a i).1.trans (Nat.mul_le_mul_left _ (hsafe a i).2)
    have h' : (s:ℝ) ≤ 4*((r:ℝ)+1)*(4*(B a i).k) := by exact_mod_cast he
    linarith
  have hj : (Fintype.card (Query r K) : ℝ) = (r:ℝ)^2 * (buckets K:ℝ) := by
    simp only [Query,Group,buckets,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  unfold perCell theta
  rw [← hj]
  refine exceptional B m (d.put L m hm hmatch) (pool reg) x y hsize H.hn hr hm
    (fun c j => ((hcen c).1 (y j)).1) (fun c j => ((hcen c).1 (x j)).2)
    H.ht hu hv (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    (Real.sq_sqrt (Nat.cast_nonneg _)).symm huv H.gap H.grows
    (fun c j => (hcen c).2 (x j) (y j)) (root_pow K).symm hT
    (Z := 16*((r:ℝ)+1)) (by positivity) H.main hw hz H.narrow
    (d.put_gap L m hm hmatch x y (by intro a i; simp [x,hcut]) (by intro a i; simp [y,hcut]))
    (fun c => by rw [layer_size _ (hm c)]; exact hM c) _
    (fun g w => likelihood reg t (length T K n - 1) g w.1 < threshold) ?_ hp
  intro a ha z
  exact d.earlier t (length T K n - 1) a ha _ z

#print axioms application
end Dasef.Corner
