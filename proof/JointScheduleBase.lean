import SharedSchedule

/-! A world assigns a physical block to every cut and every band.
The assignment needs no target, no current cell and no acceptance test. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner
open scoped Classical
variable {r K n : ℕ} {C G S : Type}

def assignment (cls : Fin r → C) (hc : Function.Surjective cls) (z : Shared.World cls hc K G S)
    (i : Index r K) : G × Fin r :=
  let σ := Mix.extend cls hc z.2.1
  let b := (cls i.1,σ i.1 i.2)
  (z.2.2 b, Schedule.order cls σ hc z.1.1.1 b (Schedule.position cls i.1))

theorem assignment_injective (cls : Fin r → C) (hc : Function.Surjective cls)
    (z : Shared.World cls hc K G S) : Function.Injective (assignment cls hc z) := by
  rintro ⟨j,k⟩ ⟨i,b⟩ h
  let σ := Mix.extend cls hc z.2.1
  have he : (cls j,σ j k) = (cls i,σ i b) := z.2.2.injective (congrArg Prod.fst h)
  have hp : Schedule.order cls σ hc z.1.1.1 (cls j,σ j k) (Schedule.position cls j) =
      Schedule.order cls σ hc z.1.1.1 (cls i,σ i b) (Schedule.position cls i) :=
    congrArg Prod.snd h
  rw [he] at hp
  have hj := Schedule.position_inj cls (congrArg Prod.fst he)
    ((Schedule.order cls σ hc z.1.1.1 _).injective hp)
  subst i
  rw [(σ j).injective (congrArg Prod.snd he)]

variable (reg : LayoutMap n r K (Decode.Alphabet r K n))
  (c : Setoid (Fin r)) (z : Shared.Universe K n c)

def block : Index r K ↪ Corner.Group K × Fin r :=
  ⟨assignment (Shared.index c) (Shared.surj c) z,
    assignment_injective (Shared.index c) (Shared.surj c) z⟩

def plan (y : Word n r) :
    Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r :=
  ⟨reg,block c z,Prod.fst,y⟩

theorem retarget_eq (x y : Word n r) :
    { plan reg c z x with target := y } = plan reg c z y := rfl

theorem block_at (j : Fin r) (k : Fin K) :
    let σ := Mix.extend (Shared.index c) (Shared.surj c) z.2.1
    let a := Shared.index c j
    let i := Schedule.leader (Shared.index c) (Shared.surj c) a
    block c z (j,k) =
      (z.2.2 (a,σ j k),z.1.1.1 (i,σ j k) (Schedule.position (Shared.index c) j)) := by
  intro σ a i
  have h : σ i = Equiv.refl _ := Mix.identity (Shared.index c) (Shared.surj c) _ _
  change (z.2.2 (a,σ j k),z.1.1.1 (i,(σ i).symm (σ j k)) (Schedule.position (Shared.index c) j)) = _
  rw [h]
  rfl

#print axioms assignment_injective
#print axioms retarget_eq
#print axioms block_at
end Dasef.Joint
