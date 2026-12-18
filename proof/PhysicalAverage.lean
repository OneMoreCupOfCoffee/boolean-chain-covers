import WordLayer
import Tile
import BandShiftWord

/-!
# Averaging the physical-word incidence over schedules and orientation seeds

Each atlas may depend on the entire seed tuple. The block law at coordinate
i uses its own seed. The denominator bound concerns all original words at
the prescribed ranks and hashes, including words missing the skeleton.
-/

noncomputable section
namespace Dasef.PhysicalAverage

open Finset Words Designation Average BandShift

abbrev Seeds (r K : ℕ) (S : Type) := Fin r × Fin K → S

variable {r K : ℕ} [NeZero K] {A P S Ω : Type}
  [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype P] [Fintype S] [Fintype Ω]

omit [NeZero K] in
/-- The marker exponent depends only on the current band tuple, even when
the increments and the entire history vary with the assignment. -/
theorem steps (m : Fin r × A → Marker) (H : Fin r → Fin K → A) (t : Fin r → Fin K)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z) :
    (∑ z, (m z).u) = ∑ j, (t j).val := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ =>
    (sum_congr rfl fun z _ => hu j z).trans (boundary_count (H j) (t j))

/-- A lower bound over full word layers from local schedule and physical
word observations. The initial word count and marker weights may depend
on all the seeds. The endpoint tests are one-sided. -/
theorem weighted_tile
    (p : P → ℝ) (hp : ∀ a, 0 ≤ p a)
    (m : P → Seeds r K S → Fin r × A → Marker)
    (b : P → Fin r × Fin K → S → Block)
    (F : P → Seeds r K S → Type) [∀ a s, Fintype (F a s)]
    (atlas : ∀ a s, Atlas Ω (F a s) r A (m a s) (blockAt (b a) s))
    (H : P → Seeds r K S → Fin r → Fin K → A)
    (t : Fin r → Fin K) (width : ℕ) (base : Fin r → ℕ)
    (u : P → Seeds r K S → Ω → Letter r)
    (d : P → Seeds r K S → Fin r → ℕ)
    (htag : ∀ a s z, (atlas a s).tag z = z)
    (hcut : ∀ a s i, (atlas a s).cut i = i.1)
    (hu : ∀ a s j z, (m a s (j,z)).u = earlierCount (H a s j) (t j) z)
    (hwidth : ∀ a s j k, (blockAt (b a) s (j,k)).w = width)
    (hreq : ∀ a s j k, Requested (blockAt (b a) s (j,k)) k (t j))
    (hmatch : ∀ a s, (atlas a s).matchesWord (u a s))
    (hz : ∀ a s z, ((atlas a s).read (u a s)).1 z = (m a s z).A)
    (hc : ∀ a s i, (((atlas a s).read (u a s)).2 i).card =
      (blockAt (b a) s i).k + (blockAt (b a) s i).earlierSteps + offset t (d a s) i)
    (ht : ∀ a s, (atlas a s).observe (u a s) = target base (H a s) t width + (d a s, 0))
    (ha : ∀ a s z, (m a s z).u ≤ (m a s z).a)
    (hv : ∀ a s z, (m a s z).v ≤ (m a s z).b)
    (w : P → Fin r × Fin K → S → ℝ) (hw : ∀ a i x, 0 ≤ w a i x)
    {ρ N δ W : ℝ} (hρ : 0 ≤ ρ) (hN0 : 0 < N) (hδ : δ ≤ 1) (hW : 0 ≤ W)
    (hN : ∀ a s, (((atlas a s).starting (start base (H a s))).card : ℝ) ≤ N)
    (hmark : ∀ a s z, ∀ j < (m a s z).u,
      ρ * (((m a s z).b + (m a s z).u - j : ℕ) : ℝ) ≤ (((m a s z).a - j : ℕ) : ℝ))
    (f D : P → Fin r × Fin K → ℝ) (hf : ∀ a i, 0 ≤ f a i) (hD : ∀ a i, 0 < D a i)
    (hstart : ∀ a i x, (b a i x).starts = f a i)
    (htest : ∀ a i, 1 - δ ≤ ∑ x, w a i x * (D a i * (b a i x).factor))
    (L : ℝ) (R : P → ℝ) (hprod : ∀ a, ∏ i, f a i / D a i = L * R a) :
    W * (1 / N) * ρ ^ (∑ j, (t j).val) *
        ((1 - δ) ^ Fintype.card (Fin r × Fin K) * L) * (∑ a, p a * R a) ≤
      W * ∑ a, p a * ∑ s, weight (w a) s *
        (atlas a s).incidence (start base (H a s)) := by
  let layer (a : P) (s : Seeds r K S) := (atlas a s).compressed (start base (H a s))
  have hadm (a : P) (s : Seeds r K S) :
      admissible (m a s) (blockAt (b a) s) (layer a s) := by
    refine ⟨ha a s, hv a s, ?_⟩
    exact restore_word (atlas a s) (H a s) t width base
      (htag a s) (hcut a s) (hu a s) (hwidth a s) (hreq a s)
      (u a s) (d a s) (hmatch a s) (hz a s) (hc a s) (ht a s)
      ((atlas a s).missed ((atlas a s).starting (start base (H a s)))).card (ha a s)
  have hden (a : P) (s : Seeds r K S) :
      (initialCount (m a s) (blockAt (b a) s) (layer a s) : ℝ) ≤ N := by
    unfold layer
    rw [← (atlas a s).full_denominator]
    exact hN a s
  simp_rw [Atlas.compress_incidence]
  exact tile p hp m b layer w hw hρ hN0 hδ hW (∑ j, (t j).val) hadm hden
    (fun a s => steps (m a s) (H a s) t (hu a s))
    hmark f D hf hD hstart htest L R hprod

#print axioms steps
#print axioms weighted_tile

end Dasef.PhysicalAverage
