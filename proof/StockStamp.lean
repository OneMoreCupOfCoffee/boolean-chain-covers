import Stock
import Stamp

/-! Transfer the balanced rows used by the normalization argument to the
physical target, including histories with repeated residue differences. -/
noncomputable section
namespace Dasef.Stock
open Finset Drift Corner Filter Layout Realization Words Stamp
open scoped Classical

variable {r K n : ℕ} {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]

omit [AddCommGroup A] [Fintype A] in
theorem physical_size (reg : LayoutMap n r K A)
    (s : Option (Fin r) → ℕ) (labels : ∀ j, Fin (s (some j)) → A)
    (e : Layers.Sites s ≃ Fin n)
    (he : ∀ x, residue reg (e x) = Fibre.tag s labels x)
    (j : Fin r) (z : A) :
    (MarkerHash.positions (labels j) z).card = sites reg (j,z) := by
  have h (x : Layers.Sites s) :
      reg (e x) = .inl (j,z) ↔ Fibre.tag s labels x = some (j,z) := by
    rw [← he x]
    unfold residue
    cases reg (e x) <;> simp
  have hh : sites reg (j,z) = (univ.filter fun x => reg x = .inl (j,z)).card := by
    unfold sites
    apply congrArg Finset.card
    exact filter_congr_decidable _ _ _
  rw [hh]
  refine card_bij (fun i _ => e ⟨some j,i⟩) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by simp [Fibre.tag,(mem_filter.mp hi).2])⟩
  · intro i _ k _ eq
    cases e.injective eq
    rfl
  · intro y hy
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective y
    have hh := (h _).mp (mem_filter.mp hy).2
    cases a with
    | none => contradiction
    | some k =>
      simp only [Fibre.tag,Option.some.injEq,Prod.mk.injEq] at hh
      obtain ⟨rfl,hi⟩ := hh
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem balanced_size (reg : LayoutMap n r K A)
    (s : Option (Fin r) → ℕ) (labels : ∀ j, Fin (s (some j)) → A)
    (e : Layers.Sites s ≃ Fin n) (hrows : ∀ j, s (some j) = regionSize n)
    (hb : Fibre.Balanced s labels) (he : ∀ x, residue reg (e x) = Fibre.tag s labels x)
    (z : Tag r A) : regionSize n ≤ Fintype.card A * (sites reg z + 1) := by
  obtain ⟨j,z⟩ := z
  have h := (abs_le.mp (hb j z)).1
  rw [physical_size reg s labels e he,hrows] at h
  have hM : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hd : (regionSize n:ℝ) / Fintype.card A ≤ (sites reg (j,z):ℝ) + 1 := by linarith
  rw [mul_comm]
  exact_mod_cast (div_le_iff₀ hM).mp hd

theorem actual (h : Speed.Large r K) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ rate r n ∧ rate r n ≤ 1 ∧
      ∀ {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A],
        Fintype.card A = modulus r K n → ∀ (reg : LayoutMap n r K A)
        (s : Option (Fin r) → ℕ) (labels : ∀ j, Fin (s (some j)) → A)
        (e : Layers.Sites s ≃ Fin n),
        (∀ j, s (some j) = regionSize n) → Fibre.Balanced s labels →
        (∀ x, residue reg (e x) = Fibre.tag s labels x) →
        ∀ (observed : Fin n → Letter r), Regular reg observed →
        ∀ (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) A r),
        d.region = reg → d.target = observed →
        ∀ (t : Fin r → Fin K) (H : Fin r → Fin K → A),
          enough d t H ∧ ∀ z, let M := marks d t H z
            ∀ j < M.u, rate r n * ((M.b + M.u - j : ℕ) : ℝ) ≤ ((M.a - j : ℕ) : ℝ) := by
  have hb := Speed.bucket_pos h
  have hd : 0 < multiplier r K := by unfold multiplier; positivity
  filter_upwards [regularity r K hd] with n ha
  refine ⟨ha.1,ha.2.1,?_⟩
  intro A _ _ _ hM reg s labels e hrows hlabels he observed hreg
  have hm : (Fintype.card A:ℝ) ≤ multiplier r K * seedCount n := by
    rw [hM,modulus,multiplier,Nat.cast_mul]
  exact ha.2.2 (Fintype.card A) Fintype.card_pos hm reg observed
    (balanced_size reg s labels e hrows hlabels he) hreg

#print axioms physical_size
#print axioms balanced_size
#print axioms actual
end Dasef.Stock
