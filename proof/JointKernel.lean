import OrientSelection
import TargetPick

/-! Build a request-free chain sampler from the starting counts alone.
For impossible widths use a truncated band, but no target may claim a
hit from it. This keeps the unconditioned state space total. -/
noncomputable section
namespace Dasef.Joint
open Finset Designation Layout Realization Chains
open scoped Classical

def makeBand (f k w : ℕ) : Band :=
  ⟨f,min k f,min w (f - min k f),by omega⟩

def kernel (f k w : ℕ) (σ : Equiv.Perm (Fin f)) : Block :=
  let b := makeBand f k w
  b.block (b.physical σ) (.later ∅)

theorem from_band (b : Band) (σ : Equiv.Perm (Fin b.f)) :
    kernel b.f b.k b.w σ = b.block (b.physical σ) (.later ∅) := by
  obtain ⟨f,k,w,h⟩ := b
  have aux (a b : ℕ) (hab : a + b ≤ f) (ha : a = k) (hb : b = w) :
      let c : Band := ⟨f,a,b,hab⟩
      let d : Band := ⟨f,k,w,h⟩
      c.block (c.physical σ) (.later ∅) = d.block (d.physical σ) (.later ∅) := by
    subst a b
    rfl
  exact aux (min k f) (min w (f - min k f)) (by omega) (by omega) (by omega)

theorem kernel_eq {f k w f' k' : ℕ}
    {σ : Equiv.Perm (Fin f)} {σ' : Equiv.Perm (Fin f')}
    (hf : f = f') (hk : k = k') (he : HEq σ σ') :
    kernel f k w σ = kernel f' k' w σ' := by
  subst f' k'
  exact congrArg (kernel f k w) (eq_of_heq he)

variable {Ω G R A : Type} {r K N : ℕ} [Fintype Ω] [LinearOrder Ω]
    (d : Plan Ω (Index r K) G R A r) (w : ℕ)
    (ω : Orient.Entries Ω G R r N) (s : Index r K → Fin N)

def allowed := ∀ i, (selected d i).card + w ≤ d.bf i

def startBlocks (i : Index r K) : Block :=
  kernel (d.bf i) (selected d i).card w (Orient.orders d i ω (s i))

omit [LinearOrder Ω] in
theorem small (i : Index r K) : (selected d i).card ≤ d.bf i := by
  simpa only [card_univ,Fintype.card_fin] using (selected d i).card_le_univ

theorem start_k (i : Index r K) : (startBlocks d w ω s i).k = (selected d i).card :=
  min_eq_left (small d i)

theorem start_w (h : allowed d w) (i : Index r K) : (startBlocks d w ω s i).w = w :=
  min_eq_left (by have hh := h i; omega)

#print axioms from_band
#print axioms kernel_eq
#print axioms small
#print axioms start_k
#print axioms start_w
end Dasef.Joint
