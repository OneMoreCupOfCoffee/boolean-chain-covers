import Realization
import PhysicalLaw
import LayoutSchedule

/-! Equation in Appendix D with the actual uniform initial word fibre,
physical sites, ordered residue updates and symmetric chain data. -/
noncomputable section
namespace Dasef.Realization
open Finset Words Layout Designation BandShift Chains Dasef.Path
open scoped Classical

variable {r K : ℕ} {Ω G R A : Type} [Fintype Ω] [NeZero K]
  [AddCommGroup A] [DecidableEq A] [Fintype A]
  (d : Plan Ω (Index r K) G R A r)
  (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
  (h : valid d t w l)
  (D : ∀ i, SCD (band d t w l h i).cube)
  (H : Fin r → Fin K → A) (base : Fin r → ℕ)

/-- The test is on all physical words before inspecting their compatibility. -/
def fibre : Finset (Ω → Letter r) :=
  univ.filter fun u => (∑ x, contribution (d.residue x) (u x)) = start base H

omit [NeZero K] [Fintype A] in
theorem physical_stat (u : Ω → Letter r) :
    (atlas d t w l h D H).observe u = ∑ x, contribution (d.residue x) (u x) :=
  d.observe_eq (m := marks d t H) (p := blocks d t w l h D) (fun _ => rfl)
    (block_size d t w l h D) u

omit [Fintype A] in
theorem physical_fibre :
    (atlas d t w l h D H).starting (start base H) = fibre d H base := by
  ext u
  simp only [Atlas.starting, fibre, mem_filter, mem_univ, true_and]
  rw [physical_stat]

/-- All tests of marker feasibility are counts on the physical target. -/
def enough : Prop := ∀ z : Tag r A,
    earlierCount (H z.1) (t z.1) z.2 ≤
      (univ.filter fun x => d.region x = .inl z ∧ d.target x = left z.1).card ∧
    times H z.1 z.2 (t z.1).val (K-1-(t z.1).val) ≤
      (univ.filter fun x => d.region x = .inl z ∧ d.target x = right z.1).card

omit [NeZero K] [Fintype A] in
theorem enough_iff :
    enough d t H ↔
    (∀ z, (marks d t H z).u ≤ (marks d t H z).a) ∧
    (∀ z, (marks d t H z).v ≤ (marks d t H z).b) := by
  simp only [enough, forall_and]
  constructor
  · rintro ⟨hu,hv⟩
    constructor
    · intro z
      unfold marks
      rw [d.smaller]
      convert! hu z using 1
      congr 1
      ext
      simp
    · intro z
      unfold marks
      rw [d.larger]
      convert! hv z using 1
      congr 1
      ext
      simp
  · rintro ⟨hu,hv⟩
    constructor
    · intro z
      have hz := hu z
      unfold marks at hz
      rw [d.smaller] at hz
      convert! hz using 1
      congr 1
      ext
      simp
    · intro z
      have hz := hv z
      unfold marks at hz
      rw [d.larger] at hz
      convert! hz using 1
      congr 1
      ext
      simp

/-- The local counts and requests here are computed, not postulated.
Any feasible target with these ranks and hashes determines a tile when
its offsets lie inside the designated bands. -/
theorem designation (hc : ∀ i, d.cut i = i.1)
    (ho : (∑ x, contribution (d.residue x) (d.target x)) = target base H t w + (l,0))
    (hm : enough d t H) :
    let L := fibre d H base
    let m := marks d t H
    let p := blocks d t w l h D
    let a := atlas d t w l h D H
    L.Nonempty ∧ sample a H t d.target L =
      (1 / (L.card : ℝ)) * (∏ z, (m z).ratio) *
        (∏ i, (p i).starts) * ∏ i, (p i).factor := by
  obtain ⟨ha,hb⟩ := (enough_iff d t H).mp hm
  dsimp only
  rw [← physical_fibre d t w l h D H base]
  refine sampled_formula (atlas d t w l h D H) H t d.target base w l
    (fun _ => rfl) hc (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (request d t w l h D H) ?_ (read_marker d t w l h D H) ?_ ?_ ha hb
  · exact d.target_matches _ _
  · intro i
    rw [read_main]
    exact count d t w l h D i
  · rw [physical_stat]
    exact ho

theorem unavailable (hm : ¬ enough d t H) :
    sample (atlas d t w l h D H) H t d.target (fibre d H base) = 0 := by
  rw [← physical_fibre d t w l h D H base, sample_eq _ _ _ _ _
    (fun _ _ => rfl) (fun _ _ => rfl) (request d t w l h D H)]
  rw [enough_iff] at hm
  by_cases ha : ∀ z, (marks d t H z).u ≤ (marks d t H z).a
  · obtain ⟨z,hz⟩ := not_forall.mp (fun hb => hm ⟨ha,hb⟩)
    exact Atlas.zero_if_short _ _ z (Or.inr (lt_of_not_ge hz))
  · obtain ⟨z,hz⟩ := not_forall.mp ha
    exact Atlas.zero_if_short _ _ z (Or.inl (lt_of_not_ge hz))

#print axioms physical_stat
#print axioms physical_fibre
#print axioms enough_iff
#print axioms designation
#print axioms unavailable
end Dasef.Realization
