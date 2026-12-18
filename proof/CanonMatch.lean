import CanonFrame
import CanonPlan
import ReserveBand

/-! An observed filling fixes both the free positions and their count.
The current relabeled chain is independent of the rest of the schedule. -/
noncomputable section
namespace Dasef.Canon
open Finset Corner Words Layout Realization Chains
variable {X A : Type} {n r K w N : ℕ}
  {B : X → Fin r → Band} {reg : LayoutMap n r K A}

structure Aligned (d : Frame B (pool reg)) (a : X) (p : ∀ j, Finset (Fin (B a j).f))
    (P : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r) (t : Fin r → Fin K) : Prop where
  region : P.region = reg
  word : P.target = d.fill a p
  query : ∀ j, (P.block (j,t j),P.cut (j,t j)) = d.block a j
  cut : ∀ j, P.cut (j,t j) = j

variable {d : Frame B (pool reg)} {a : X} {p : ∀ j, Finset (Fin (B a j).f)}
    {P : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r} {t : Fin r → Fin K}
    (H : Aligned d a p P t) {l : Fin r → ℕ}

include H in
theorem same_sites (j : Fin r) :
    Set.range (free d a j) = {z | P.main (j,t j) z} := by
  rw [free_range d a p,← H.query j]
  ext z
  simp [pool,Plan.main,H.region,H.word,H.cut]

include H in
theorem same_counts (j : Fin r) :
    (B a j).f = P.bf (j,t j) ∧ (p j).card = (selected P (j,t j)).card := by
  have he := (same_sites H j).trans (sites_range P (j,t j)).symm
  have hh := sizes he P.target (P.cut (j,t j))
  rw [← selected_eq P (j,t j),H.word,H.cut,free_choice] at hh
  exact hh

include H in
theorem fits (hw : ∀ j, (B a j).w = w) (hp : ∀ j, (p j).card = (B a j).k+l j) :
    ReserveBand.Fits P t w l (B a) := by
  intro j
  obtain ⟨hf,hc⟩ := same_counts H j
  exact ⟨hf,hw j,by rw [← selected_tally,← hc,hp]⟩

def frameLabel (d : Frame B (pool reg)) (a : X) (p : ∀ j, Finset (Fin (B a j).f))
    (fixed : Fin r → Fin N) (ω : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r N)
    (j : Fin r) : Fin (B a j).count :=
  let b := B a j
  let σ := orientation (free d a j) (ω (fixed j) (d.block a j))
  b.relabel σ (b.owner (b.physical σ) (p j))

include H in
theorem same_owner (hv : valid P t w l) (hl : ∀ j, l j ≤ w)
    (fixed : Fin r → Fin N) (ω : Orient.Entries (Fin n) (Corner.Group K) (Fin r) r N)
    (j : Fin r) (s : Fin N) (hb : band P t w l hv (j,t j) = B a j) :
    let i := (j,t j)
    let b := band P t w l hv i
    let σ := Orient.orders P i ω (fixed j)
    Fin.cast (congrArg Band.count hb)
      (b.relabel σ (b.owner (Orient.oriented P t w l hv (Orient.orders P) fixed ω i s)
        (selected P i))) = frameLabel d a p fixed ω j := by
  refine (current P t w l hv fixed ω hl j s hb (free d a j) (same_sites H j)).trans ?_
  rw [H.query,H.word,H.cut]
  unfold owner
  rw [free_choice]
  rfl

#print axioms same_sites
#print axioms same_counts
#print axioms fits
#print axioms same_owner
end Dasef.Canon
