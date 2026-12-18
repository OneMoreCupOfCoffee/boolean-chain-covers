import LayoutSchedule

/-! Sample one independent permutation per nonleader. Its restriction to
the synchronizing event gives a single common set of unoccupied slots.
The test is free to depend on the entire table of permutations. -/
noncomputable section
namespace Dasef.Mix
open Finset Layout Schedule Restriction
open scoped Classical

theorem restrict_mean {X : Type} [Fintype X] (A : X → Prop) [DecidablePred A]
    (hne : Nonempty {x // A x}) (F : X → ℝ) :
    mean (fun x => if A x then F x else 0) =
      mean (fun x => if A x then 1 else 0) * mean (fun p : {x // A x} => F p.val) := by
  have h : ∀ x, x ∈ univ.filter A ↔ A x := fun x => by simp
  have hpos : (Fintype.card {x // A x} : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold mean
  rw [← sum_filter, ← sum_filter, sum_subtype _ h, sum_subtype _ h,
    sum_const,card_univ,nsmul_eq_mul,mul_one, div_mul_div_comm,
    mul_comm (Fintype.card {x // A x} : ℝ),
    mul_div_mul_right _ _ hpos]

variable {r K : ℕ} {C : Type} (cls : Fin r → C) (hc : Function.Surjective cls)

def chief : C ↪ Fin r := ⟨leader cls hc, Function.LeftInverse.injective (leader_class cls hc)⟩

abbrev Follower := Pinned.Free (chief cls hc)
abbrev Table (K : ℕ) := Follower cls hc → Equiv.Perm (Fin K)

variable (t : Fin r → Fin K)

def now (c : C) := t (leader cls hc c)

abbrev agree (u : Table cls hc K) := ∀ j, u j (t j.val) = now cls hc t (cls j.val)

abbrev Active := {u : Table cls hc K // agree cls hc t u}

theorem exists_active : Nonempty (Active cls hc t) :=
  ⟨⟨fun j => Equiv.swap (t j.val) (now cls hc t (cls j.val)),
    fun _ => Equiv.swap_apply_left _ _⟩⟩

def extend (u : Table cls hc K) (j : Fin r) : Equiv.Perm (Fin K) :=
  if h : j ∈ (Set.range (chief cls hc))ᶜ then u ⟨j,h⟩ else Equiv.refl _

theorem identity (u : Table cls hc K) (c : C) :
    extend cls hc u (leader cls hc c) = Equiv.refl _ := by
  have hn : leader cls hc c ∉ (Set.range (chief cls hc))ᶜ :=
    fun he => he ⟨c,rfl⟩
  exact dite_eq_right hn

theorem agree_iff (u : Table cls hc K) :
    agree cls hc t u ↔ ∀ j, extend cls hc u j (t j) = now cls hc t (cls j) := by
  constructor
  · intro ha j
    by_cases h : j ∈ Set.range (chief cls hc)
    · obtain ⟨c,rfl⟩ := h
      change extend cls hc u (leader cls hc c) _ = now cls hc t (cls (leader cls hc c))
      rw [identity, leader_class cls hc]
      rfl
    · rw [extend,dite_eq_left (show j ∈ (Set.range (chief cls hc))ᶜ from h)]
      exact ha ⟨j,h⟩
  · intro h j
    have hj := h j.val
    rw [extend,dite_eq_left j.property] at hj
    exact hj

def synced (p : Active cls hc t) := extend cls hc p.val

theorem aligned (p : Active cls hc t) (j : Fin r) :
    synced cls hc t p j (t j) = now cls hc t (cls j) :=
  (agree_iff cls hc t p.val).mp p.property j

variable [Fintype C]

theorem followers : Fintype.card (Follower cls hc) = r - Fintype.card C := by
  simpa only [Fintype.card_fin] using Pinned.free_card (chief cls hc)

theorem masked_sync (F : Table cls hc K → ℝ) :
    mean (fun u => if agree cls hc t u then F u else 0) =
      (1 / (K : ℝ)) ^ (r - Fintype.card C) *
        mean (fun p : Active cls hc t => F p.val) := by
  rw [restrict_mean (agree cls hc t) (exists_active cls hc t)]
  have h := synchronization (fun j : Follower cls hc => t j.val)
    (fun j => now cls hc t (cls j.val))
  rw [Fintype.card_fin,followers] at h
  exact congrArg (fun x => x * mean (fun p : Active cls hc t => F p.val)) h

#print axioms restrict_mean
#print axioms exists_active
#print axioms identity
#print axioms agree_iff
#print axioms aligned
#print axioms followers
#print axioms masked_sync
end Dasef.Mix
