import WordLayer
import TargetPick
import Updates
import BandShiftWord

/-! Integrate the sequential marker process and all block draws over the
uniform word fibre. This step allows a tile that misses the bottom rank. -/
noncomputable section
namespace Dasef.Path
open Words Finset Designation BandShift
open scoped Classical

variable {r K : ℕ} {A Ω F : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
  {m : Fin r × A → Marker} {p : Fin r × Fin K → Block}
  (a : Atlas Ω F r A m p) (H : Fin r → Fin K → A) (t : Fin r → Fin K)
  (u : Ω → Letter r)

/-- The words tested here include all initial placements of the letters,
even placements inconsistent with the target. Errors are never retried. -/
def sample (L : Finset (Ω → Letter r)) : ℝ :=
  draw L fun x => if a.matchesWord x then
      follow m (past H t) (future H t) (a.read x).1 *
        tileDraw p t (a.read u).2 (a.read x).2
    else 0

variable [Fintype Ω] [NeZero K] (base : Fin r → ℕ)

private theorem counts_agree {Z : Type} [DecidableEq Z] (b : BEq Z) [@LawfulBEq Z b]
    (z : Z) (s : List Z) : @List.count Z (instBEqOfDecidableEq) z s = @List.count Z b z s := by
  change List.countP (fun x => decide (x = z)) s = List.countP (fun x => x == z) s
  congr 1
  funext x
  by_cases h : x = z <;> simp [h]

theorem sample_eq
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hv : ∀ j z, (m (j,z)).v = times H j z (t j).val (K-1-(t j).val))
    (hq : ∀ i, (p i).request = identify (p i) i.2 (t i.1) ((a.read u).2 i)) :
    sample a H t u (a.starting (start base H)) = a.incidence (start base H) := by
  have hx (z : Fin r × A) : (past H t).count z = (m z).u := by
    rcases z with ⟨j,z⟩
    rw [past_count, hu]
  have hy (z : Fin r × A) : (future H t).count z = (m z).v := by
    rcases z with ⟨j,z⟩
    rw [future_count, hv]
  have hm := marker_law m (past H t) (future H t)
    (fun z => (counts_agree (inferInstance : BEq (Fin r × A)) z _).trans (hx z))
    (fun z => (counts_agree (inferInstance : BEq (Fin r × A)) z _).trans (hy z))
  unfold sample Atlas.incidence Atlas.kernel
  simp only [hm, tileDraw_law p t _ hq]

variable [Fintype F]

theorem sampled_formula (w : ℕ) (d : Fin r → ℕ)
    (htag : ∀ z, a.tag z = z) (hcut : ∀ i, a.cut i = i.1)
    (hu : ∀ j z, (m (j,z)).u = earlierCount (H j) (t j) z)
    (hv : ∀ j z, (m (j,z)).v = times H j z (t j).val (K-1-(t j).val))
    (hw : ∀ i, (p i).w = w)
    (hq : ∀ i, (p i).request = identify (p i) i.2 (t i.1) ((a.read u).2 i))
    (hmatch : a.matchesWord u) (hz : ∀ z, (a.read u).1 z = (m z).A)
    (hc : ∀ i, ((a.read u).2 i).card = (p i).k +
      (if i.2 < t i.1 then w else 0) + offset t d i)
    (ht : a.observe u = target base H t w + (d,0))
    (ha : ∀ z, (m z).u ≤ (m z).a) (hb : ∀ z, (m z).v ≤ (m z).b) :
    let L := a.starting (start base H)
    L.Nonempty ∧ sample a H t u L =
      (1 / (L.card : ℝ)) * (∏ z, (m z).ratio) *
        (∏ i, (p i).starts) * ∏ i, (p i).factor := by
  have hp (j b) := identified (p (j,b)) b (t j) _ (hq (j,b))
  have hcounts (i : Fin r × Fin K) :
      ((a.read u).2 i).card = (p i).k + (p i).earlierSteps + offset t d i := by
    rw [hc, earlier_steps (p i) i.2 (t i.1) w (hw i) (hp i.1 i.2)]
  have hrestore := word_shift a H t w base htag hcut hu (fun j b => hw (j,b))
    hp u d hmatch hz hcounts ht
  dsimp only
  rw [sample_eq a H t u base hu hv hq]
  exact a.full_formula (start base H) ha hb hrestore

#print axioms sample_eq
#print axioms sampled_formula
end Dasef.Path
