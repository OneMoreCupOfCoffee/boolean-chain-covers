import WordExperiment
import RealFactors
import PhysicalAverage

/-! One-sided estimate from the actual word experiment. No initialCount,
compressed layer, endpoint identification or assumed product factorization
in the hypotheses. The tests concern full physical word fibres. -/
noncomputable section
namespace Dasef.Realization
open Finset Layout Words Designation Chains BandShift PhysicalAverage
open scoped Classical
variable {Ω G R A P S : Type} {r K : ℕ} [Fintype Ω] [AddCommGroup A]
    [Fintype A] [DecidableEq A] [NeZero K] [Fintype P] [Fintype S]

/-- Fixing the other seeds has no effect on this block's decomposition. -/
def seeded (d : Plan Ω (Index r K) G R A r) (t : Fin r → Fin K) (w : ℕ)
    (l : Fin r → ℕ) (h : valid d t w l)
    (D : ∀ i, S → SCD (band d t w l h i).cube) (i : Index r K) (x : S) :=
  blocks d t w l h (fun j => D j x) i

/-- For each schedule, the target and the positions of its active sites
are fixed while the marker history may depend on every seed. -/
theorem average
    (q : P → ℝ) (hq : ∀ a, 0 ≤ q a)
    (d : P → Plan Ω (Index r K) G R A r)
    (t : Fin r → Fin K) (w : ℕ) (l base : Fin r → ℕ)
    (h : ∀ a, valid (d a) t w l)
    (D : ∀ a i, S → SCD (band (d a) t w l (h a) i).cube)
    (H : P → Seeds r K S → Fin r → Fin K → A)
    (hc : ∀ a i, (d a).cut i = i.1)
    (ho : ∀ a s, (∑ x, contribution ((d a).residue x) ((d a).target x)) =
      target base (H a s) t w + (l,0))
    (hm : ∀ a s, enough (d a) t (H a s))
    (weights : P → Index r K → S → ℝ) (hw : ∀ a i x, 0 ≤ weights a i x)
    {ρ N δ W : ℝ} (hρ : 0 ≤ ρ) (hN0 : 0 < N) (hδ : δ ≤ 1) (hW : 0 ≤ W)
    (hN : ∀ a s, ((fibre (d a) (H a s) base).card : ℝ) ≤ N)
    (hmark : ∀ a s z, let M := marks (d a) t (H a s) z
                      ∀ j < M.u, ρ * (((M.b + M.u - j : ℕ)) : ℝ) ≤ ((M.a - j : ℕ) : ℝ))
    (htest : ∀ a i, 1 - δ ≤ ∑ x, weights a i x *
      (den (d a) t w l (h a) i * (seeded (d a) t w l (h a) (D a) i x).factor))
    (L : ℝ) (hL : ∀ a, currentProduct (d a) t w l (h a) = L) :
    W * (1 / N) * ρ ^ (∑ j, (t j).val) *
      ((1 - δ) ^ Fintype.card (Index r K) * L) *
      (∑ a, q a * earlierProduct (d a) t w) ≤
        W * ∑ a, q a * ∑ s, Average.weight (weights a) s *
          Dasef.Path.sample (atlas (d a) t w l (h a) (fun i => D a i (s i)) (H a s))
            (H a s) t (d a).target (fibre (d a) (H a s) base) := by
  let B := fun a => seeded (d a) t w l (h a) (D a)
  let M := fun a s => marks (d a) t (H a s)
  let O := fun a (s : Seeds r K S) i => D a i (s i)
  let X := fun a s => atlas (d a) t w l (h a) (O a s) (H a s)
  have hs (a s) :
      Dasef.Path.sample (X a s) (H a s) t (d a).target (fibre (d a) (H a s) base) =
      (X a s).incidence (start base (H a s)) := by
    rw [← physical_fibre (d a) t w l (h a) (O a s) (H a s) base]
    exact Dasef.Path.sample_eq _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (request (d a) t w l (h a) (O a s) (H a s))
  change _ ≤ W * ∑ a, q a * ∑ s, Average.weight (weights a) s *
      Dasef.Path.sample (X a s) (H a s) t (d a).target (fibre (d a) (H a s) base)
  simp_rw [hs]
  have hp (a s) (j b) : Requested (Average.blockAt (B a) s (j,b)) b (t j) :=
    Dasef.Path.identified _ _ _ _ (request (d a) t w l (h a) (O a s) (H a s) (j,b))
  refine weighted_tile q hq M B (fun a _ => (d a).Frozen) X H t w base
    (fun a _ => (d a).target) (fun _ _ => l)
    (fun _ _ _ => rfl) (fun a _ => hc a) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    hp (fun a s => (d a).target_matches (m := M a s) (p := blocks (d a) t w l (h a) (O a s))
        (fun _ => rfl) (block_size (d a) t w l (h a) (O a s))) (fun _ _ _ => rfl) ?_ ?_
    (fun a s => ((enough_iff _ _ _).mp (hm a s)).1)
    (fun a s => ((enough_iff _ _ _).mp (hm a s)).2)
    weights hw hρ hN0 hδ hW ?_ hmark (fun a => f (d a) t w l (h a))
    (fun a => den (d a) t w l (h a))
    (fun a => f_nonneg _ _ _ _ (h a)) (fun a => den_pos _ _ _ _ (h a))
    (fun a i x => hstart (d a) t w l (h a) (fun j => D a j x) i)
    htest L (fun a => earlierProduct (d a) t w) ?_
  · intro a s i
    rw [earlier_steps _ _ _ w rfl (hp a s i.1 i.2)]
    exact count (d a) t w l (h a) (O a s) i
  · intro a s
    exact (physical_stat (d a) t w l (h a) (O a s) (H a s) (d a).target).trans (ho a s)
  · intro a s
    have hv := hN a s
    rw [← physical_fibre (d a) t w l (h a) (O a s) (H a s) base] at hv
    exact hv
  · intro a
    rw [hprod, hL]

#print axioms average
end Dasef.Realization
