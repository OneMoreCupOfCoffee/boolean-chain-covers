import Orient
import OrientTable
import WordSites

/-! The table orders physical sites. A change of their local enumeration
preserves the ranked subset and hence the canonical label of its chain. -/
noncomputable section
namespace Dasef.Canon
open Finset Words Chains
variable {Ω : Type} [LinearOrder Ω] {f r : ℕ}

def orientation (e : Fin f ↪ Ω) (π : Equiv.Perm Ω) :=
  Orient.ranks (e.trans π.toEmbedding)

def chosen (e : Fin f ↪ Ω) (x : Ω → Letter r) (j : Fin r) :=
  decode j (fun i => x (e i))

def ranked (e : Fin f ↪ Ω) (x : Ω → Letter r) (j : Fin r) (π : Equiv.Perm Ω) :=
  (chosen e x j).map (orientation e π).toEmbedding

theorem same_rank {e e' : Fin f ↪ Ω} (he : Set.range e = Set.range e')
    (π : Equiv.Perm Ω) {i i' : Fin f} (hi : e i = e' i') :
    orientation e π i = orientation e' π i' := by
  have hu : univ.map e = univ.map e' := by
    ext y
    simpa [Set.mem_range] using Set.ext_iff.mp he y
  apply Fin.ext
  change (Orient.below (e.trans π.toEmbedding) i).card =
    (Orient.below (e'.trans π.toEmbedding) i').card
  unfold Orient.below
  rw [← map_map,← map_map,hu]
  simp only [Function.Embedding.trans_apply,hi]

theorem ranked_subset {e e' : Fin f ↪ Ω} (he : Set.range e = Set.range e')
    (x : Ω → Letter r) (j : Fin r) (π : Equiv.Perm Ω) :
    ranked e x j π ⊆ ranked e' x j π := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨k,hk⟩ := (Set.ext_iff.mp he (e i)).mp (Set.mem_range_self i)
  refine mem_map.mpr ⟨k,?_,same_rank he.symm π hk⟩
  simpa [chosen,decode,hk] using hi

theorem ranked_eq {e e' : Fin f ↪ Ω} (he : Set.range e = Set.range e')
    (x : Ω → Letter r) (j : Fin r) (π : Equiv.Perm Ω) :
    ranked e x j π = ranked e' x j π :=
  Subset.antisymm (ranked_subset he x j π) (ranked_subset he.symm x j π)

theorem chosen_card {e e' : Fin f ↪ Ω} (he : Set.range e = Set.range e')
    (x : Ω → Letter r) (j : Fin r) :
    (chosen e x j).card = (chosen e' x j).card := by
  simpa only [ranked,card_map] using congrArg Finset.card (ranked_eq he x j (Equiv.refl Ω))

def owner (b : Band) (e : Fin b.f ↪ Ω) (x : Ω → Letter r) (j : Fin r) (π : Equiv.Perm Ω) :=
  b.relabel (orientation e π) (b.owner (b.physical (orientation e π)) (chosen e x j))

theorem owner_eq (b : Band) {e e' : Fin b.f ↪ Ω} (he : Set.range e = Set.range e')
    (x : Ω → Letter r) (j : Fin r) (π : Equiv.Perm Ω)
    (h : b.k ≤ (chosen e x j).card ∧ (chosen e x j).card ≤ b.k + b.w) :
    owner b e x j π = owner b e' x j π := by
  have hh := chosen_card he x j
  unfold owner
  rw [b.physical_owner _ _ h,b.physical_owner _ _ (by rw [← hh]; exact h)]
  exact congrArg (b.owner b.canonical) (ranked_eq he x j π)

theorem transport {b b' : Band} (hb : b = b') {e : Fin b.f ↪ Ω} {e' : Fin b'.f ↪ Ω}
    (he : Set.range e = Set.range e') (x : Ω → Letter r) (j : Fin r) (π : Equiv.Perm Ω)
    (h : b.k ≤ (chosen e x j).card ∧ (chosen e x j).card ≤ b.k + b.w) :
    Fin.cast (congrArg Band.count hb) (owner b e x j π) = owner b' e' x j π := by
  subst b'
  exact owner_eq b he x j π h

#print axioms same_rank
#print axioms ranked_subset
#print axioms ranked_eq
#print axioms chosen_card
#print axioms owner_eq
#print axioms transport
end Dasef.Canon
