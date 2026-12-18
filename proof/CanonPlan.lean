import Canon
import OrientSelection

/-! The compressed order read by the actual plan agrees with the one
read by any other enumeration of its active physical positions. -/
noncomputable section
namespace Dasef.Canon
open Layout Realization Chains Words
variable {Ω G R A : Type} [Fintype Ω] {r K n : ℕ}
  (d : Plan Ω (Index r K) G R A r)

theorem sites_range (i : Index r K) :
    Set.range (Orient.sites d i) = {z | d.main i z} := by
  let e := d.blockSite (k := d.bf) (fun _ => rfl) i
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact (e j).property
  · intro hz
    obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem selected_eq (i : Index r K) :
    selected d i = chosen (Orient.sites d i) d.target (d.cut i) := rfl

variable [LinearOrder Ω] (t : Fin r → Fin K) (w : ℕ) (l : Fin r → ℕ)
  (hv : valid d t w l) (fixed : Fin r → Fin n) (ω : Orient.Entries Ω G R r n)

theorem orders_eq (i : Index r K) (s : Fin n) :
    Orient.orders d i ω s =
      orientation (Orient.sites d i) (ω s (d.block i,d.cut i)) := rfl

theorem planned (i : Index r K) (s : Fin n) (e : Fin (d.bf i) ↪ Ω)
    (he : Set.range e = {z | d.main i z}) :
    (selected d i).map (Orient.orders d i ω s).toEmbedding =
      ranked e d.target (d.cut i) (ω s (d.block i,d.cut i)) :=
  ranked_eq ((sites_range d i).trans he.symm) d.target (d.cut i) _

theorem fixed_order (j : Fin r) (s : Fin n) :
    Orient.oriented d t w l hv (Orient.orders d) fixed ω (j,t j) s =
      (band d t w l hv (j,t j)).physical (Orient.orders d (j,t j) ω (fixed j)) := by
  simp [Orient.oriented]

theorem current (hl : ∀ i, l i ≤ w) (j : Fin r) (s : Fin n)
    {B : Band} (hb : band d t w l hv (j,t j) = B) (e : Fin B.f ↪ Ω)
    (he : Set.range e = {z | d.main (j,t j) z}) :
    let i := (j,t j)
    let b := band d t w l hv i
    let σ := Orient.orders d i ω (fixed j)
    Fin.cast (congrArg Band.count hb)
      (b.relabel σ (b.owner (Orient.oriented d t w l hv (Orient.orders d) fixed ω i s)
        (selected d i))) =
      owner B e d.target (d.cut i) (ω (fixed j) (d.block i,d.cut i)) := by
  dsimp only
  rw [fixed_order]
  exact transport hb ((sites_range d (j,t j)).trans he.symm) d.target (d.cut (j,t j))
    (ω (fixed j) (d.block (j,t j),d.cut (j,t j)))
    (current_rank d t w l hv (fun i => (band d t w l hv i).canonical) hl j)

#print axioms sites_range
#print axioms selected_eq
#print axioms orders_eq
#print axioms planned
#print axioms fixed_order
#print axioms current
end Dasef.Canon
