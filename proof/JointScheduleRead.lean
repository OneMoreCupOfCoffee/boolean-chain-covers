import JointScheduleBase
import SharedSeen

/-! Direct readout at any synchronized tuple of the shared schedule.
This does not assume the existence of a target or a path sample. -/
noncomputable section
namespace Dasef.Joint
open Finset Layout Corner
open scoped Classical
variable {r K n : ℕ} [NeZero (Stamp.modulus r K n)] (c : Setoid (Fin r))
  (z : Shared.Universe K n c) (t : Fin r → Fin K)

def keys : Fin r → Corner.Group K :=
  History.key (Decode.codec r K n) (History.view (Shared.trajectory c z) t)

theorem component (j : Fin r) :
    (Decode.codec r K n).symm (History.view (Shared.trajectory c z) t j) =
      (z.2.2 (Shared.index c j,Mix.extend (Shared.index c) (Shared.surj c) z.2.1 j (t j)),
        z.1.1.1 (j,t j),z.1.1.2 (j,t j)) :=
  (Decode.codec r K n).symm_apply_apply _

variable (hs : Mix.agree (Shared.index c) (Shared.surj c) t z.2.1)

include hs in
theorem key_at (j : Fin r) :
    keys c z t j =
      z.2.2 (Shared.index c j,Mix.now (Shared.index c) (Shared.surj c) t (Shared.index c j)) := by
  rw [keys,History.key,component,(Mix.agree_iff _ _ _ _).mp hs j]

include hs in
theorem keys_eq (i j : Fin r) :
    keys c z t i = keys c z t j ↔ Shared.index c i = Shared.index c j := by
  rw [key_at c z t hs,key_at c z t hs,Function.Embedding.apply_eq_iff_eq]
  exact ⟨fun h => congrArg Prod.fst h,fun h => by rw [h]⟩

include hs in
theorem readout (j : Fin r) :
    History.readout (Decode.codec r K n) (History.view (Shared.trajectory c z) t) j =
      (block c z (j,t j),z.1.1.2 (j,t j)) := by
  let g := keys c z t
  let i := Schedule.leader (Shared.index c) (Shared.surj c) (Shared.index c j)
  have hi : History.first g j = i :=
    Decode.first_eq g (Shared.index c) (Shared.surj c) j (fun k => (keys_eq c z t hs k j).symm)
  have hp : Schedule.position g j = Schedule.position (Shared.index c) j := by
    apply Fin.ext
    change (Schedule.before g j).card = (Schedule.before (Shared.index c) j).card
    apply congrArg Finset.card
    ext k
    simp only [g,Schedule.before,mem_filter,keys_eq c z t hs k j]
  let σ := Mix.extend (Shared.index c) (Shared.surj c) z.2.1
  have ht : σ j (t j) = t i := (Mix.agree_iff _ _ _ _).mp hs j
  have hg : g j = z.2.2 (Shared.index c j,t i) := key_at c z t hs j
  let v := History.view (Shared.trajectory c z) t
  change ((g j,((Decode.codec r K n).symm (v (History.first g j))).2.1 (Schedule.position g j)),
    ((Decode.codec r K n).symm (v j)).2.2) = _
  rw [hi,hp,hg]
  unfold v
  rw [component,component,block_at]
  change _ = ((z.2.2 (Shared.index c j,σ j (t j)),
      z.1.1.1 (i,σ j (t j)) (Schedule.position (Shared.index c) j)),z.1.1.2 (j,t j))
  rw [ht]

include hs in
theorem recover (reg : LayoutMap n r K (Decode.Alphabet r K n)) (x : Word n r)
    (hx : Decode.hash reg x = History.view (Shared.trajectory c z) t) (j : Fin r) :
    ((Decode.rule reg x j).1,Decode.seed reg x j) =
      (block c z (j,t j),z.1.1.2 (j,t j)) := by
  rw [← Decode.readout,hx]
  exact readout c z t hs j

#print axioms component
#print axioms key_at
#print axioms keys_eq
#print axioms readout
#print axioms recover
end Dasef.Joint
