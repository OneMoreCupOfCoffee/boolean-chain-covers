import DecodeHash

/-! The measured word statistic supplies the physical observation
condition simultaneously for all synchronized plans and seed tuples. -/
noncomputable section
namespace Dasef.Decode
open Finset Corner Layout Words Realization
open scoped Classical

variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)]
  (reg : LayoutMap n r K (Alphabet r K n)) (x : Word n r) (t : Fin r → Fin K)

abbrev State :=
  Mix.State (classes (group reg x)) (onto (group reg x)) t (ids (group reg x))

abbrev plan (a : State reg x t) :=
  Mix.plans (classes (group reg x)) (onto (group reg x)) t (ids (group reg x))
    reg x (perm reg x) a

abbrev history (a : State reg x t) (s : Index r K → Seed n) :=
  Mix.history (classes (group reg x)) (onto (group reg x)) t (ids (group reg x))
    (perm reg x) (seed reg x) (codec r K n) a s

theorem nonempty (h : r*K ≤ buckets K) : Nonempty (State reg x t) := by
  obtain ⟨a⟩ := Mix.exists_active (classes (group reg x)) (onto (group reg x)) t
  obtain ⟨b⟩ := Mix.room (classes (group reg x)) (onto (group reg x)) t (ids (group reg x))
    (by rw [Fintype.card_fin]; exact h)
  exact ⟨(a,b,fun _ => Equiv.refl _)⟩

theorem current (a : State reg x t) (s : Index r K → Seed n) (j : Fin r) :
    history reg x t a s j (t j) = hash reg x j := by
  rw [history,Mix.marker]
  exact encode reg x j

theorem tags (a : State reg x t) (i : Fin n) :
    (plan reg x t a).residue i = Stamp.residue reg i := by
  have he : (plan reg x t a).region = reg := rfl
  unfold Plan.residue Stamp.residue
  rw [he]
  cases reg i <;> rfl

theorem observe (base l : Fin r → ℕ) (w : ℕ)
    (hr : ∀ j, Fibre.initial (Layers.tally x) j = base j + (t j).val * (w+1) + l j)
    (a : State reg x t) (s : Index r K → Seed n) :
    (∑ i, contribution ((plan reg x t a).residue i) (x i)) =
      BandShift.target base (history reg x t a s) t w + (l,0) := by
  simp_rw [tags]
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ i, ranks (x i)) = (fun j => base j + (t j).val * (w+1)) + l
    rw [← Frame.cumulative]
    exact funext hr
  · change hash reg x = (fun j => history reg x t a s j (t j)) + 0
    rw [add_zero]
    exact (funext (current reg x t a s)).symm

#print axioms nonempty
#print axioms current
#print axioms tags
#print axioms observe
end Dasef.Decode
