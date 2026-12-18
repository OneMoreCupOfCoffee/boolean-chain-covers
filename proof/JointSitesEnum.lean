import JointSitesMatch
import JointSitesRaw

/-! The projected site enumerations agree index by index under retargeting.
The proof unfolds only the predicate argument of the finite enumeration. -/
noncomputable section
namespace Dasef.Joint
open Layout Words
variable {Ω I G R A : Type} {r : ℕ} [Fintype Ω]

def marker_pos (d : Plan Ω I G R A r) (z : Tag r A) (u : Fin (d.mf z)) : Ω :=
  (d.markerSite (n := d.mf) (fun _ => rfl) z u).val

def block_pos (d : Plan Ω I G R A r) (i : I) (u : Fin (d.bf i)) : Ω :=
  (d.blockSite (k := d.bf) (fun _ => rfl) i u).val

def mlow (d : Plan Ω I G R A r) (z : Tag r A) : Finset (Fin (d.mf z)) :=
  decode z.1 (fun u => d.target (marker_pos d z u))

omit [Fintype Ω] in
theorem fn_heq {f g : ℕ} (he : f = g) {a : Fin f → Ω} {b : Fin g → Ω}
    (h : ∀ u, a u = b (Fin.cast he u)) : HEq a b := by
  subst g
  exact heq_of_eq (funext h)

namespace Compatible
variable {d : Plan Ω I G R A r} {y : Ω → Letter r} (e : Compatible d y)
include e

theorem mf (z : Tag r A) : d.mf z = (retarget d y).mf z :=
  congrArg num (congrFun e.marker z)

theorem bf (i : I) : d.bf i = (retarget d y).bf i :=
  congrArg num (congrFun e.main i)

theorem mf_all : d.mf = (retarget d y).mf := funext e.mf

theorem bf_all : d.bf = (retarget d y).bf := funext e.bf

theorem marker_site (z : Tag r A) (u : Fin (d.mf z)) :
    marker_pos d z u = marker_pos (retarget d y) z (Fin.cast (e.mf z) u) :=
  raw_eq (congrFun e.marker z) rfl rfl (e.mf z) u

theorem block_site (i : I) (u : Fin (d.bf i)) :
    block_pos d i u = block_pos (retarget d y) i (Fin.cast (e.bf i) u) :=
  raw_eq (congrFun e.main i) rfl rfl (e.bf i) u

theorem marker_sites : HEq (marker_pos d) (marker_pos (retarget d y)) :=
  family_heq (B := fun f => Fin f → Ω) e.mf_all
    (fun z => fn_heq (e.mf z) (e.marker_site z))

theorem block_sites : HEq (block_pos d) (block_pos (retarget d y)) :=
  family_heq (B := fun f => Fin f → Ω) e.bf_all
    (fun i => fn_heq (e.bf i) (e.block_site i))

end Compatible

#print axioms fn_heq
#print axioms Compatible.mf
#print axioms Compatible.bf
#print axioms Compatible.mf_all
#print axioms Compatible.bf_all
#print axioms Compatible.marker_site
#print axioms Compatible.block_site
#print axioms Compatible.marker_sites
#print axioms Compatible.block_sites
end Dasef.Joint
