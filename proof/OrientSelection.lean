import OrientTest
import OrientTable
import SeedDecay

/-! The orientation table is sampled once for the whole family, before
any word is discarded. The parameter P x lists physical plans for each
witness x. It may be empty. Table entries are shared even across words. -/

noncomputable section
namespace Dasef.Orient
open Finset Designation Selection Realization Layout Chains
open scoped Classical

variable {Ω G R A W : Type} {r K n : ℕ} [Fintype Ω] [LinearOrder Ω] [Fintype G] [Fintype R]
    [DecidableEq G] [DecidableEq R]
    (d : Plan Ω (Index r K) G R A r)

abbrev Entries (Ω G R : Type) (r n : ℕ) := Table ((G × R) × Fin r) Ω n

def sites (i : Index r K) : Fin (d.bf i) ↪ Ω :=
  (d.blockSite (k := d.bf) (fun _ => rfl) i).toEmbedding.trans (Function.Embedding.subtype _)

def orders (i : Index r K) (ω : Entries Ω G R r n) :=
  observe (d.block i, d.cut i) (sites d i) ω

theorem orders_law (i : Index r K) :
    Marginal uniform (orders (n := n) d i) uniform :=
  product_law (d.block i, d.cut i) (sites d i)

variable [Fintype W] {P : W → Type} [∀ x, Fintype (P x)]
    (D : ∀ x, P x → Plan Ω (Index r K) G R A r)
    (T : ∀ x, P x → Fin r → Fin K) (w : ℕ)
    (L : ∀ x, P x → Fin r → ℕ) (H : ∀ x a, valid (D x a) (T x a) w (L x a))

def checks (n : ℕ) (x : W) (j : Σ a, Off (T x a)) :
    Test (uniform (S := Entries Ω G R r n)) n (↑(w+1 : ℕ)) :=
  test (D x j.1) (T x j.1) w (L x j.1) (H x j.1) (orders (D x j.1))
    (orders_law (D x j.1)) j.2

private theorem full_mass {B : Type} [Fintype B] [Nonempty B] :
    (∑ b : B, uniform b) = 1 := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold uniform
  rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div, div_self hB]

set_option maxHeartbeats 400000 in
theorem simultaneous (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (ω : Entries Ω G R r n) (E : Finset W),
      (E.card : ℝ) ≤ (∑ x, (Fintype.card (Σ a, Off (T x a)) : ℝ)) *
        Real.exp (-(n : ℝ) * δ^2 / (4*↑(w+1 : ℕ))) ∧
      ∀ x, x ∉ E → ∀ (a : P x) (fixed : Fin r → Fin n) (i : Index r K),
        1 - δ ≤ ∑ s : Fin n, uniform s *
          (den (D x a) (T x a) w (L x a) (H x a) i *
            (seeded (D x a) (T x a) w (L x a) (H x a)
              (oriented (D x a) (T x a) w (L x a) (H x a) (orders (D x a)) fixed ω) i s).factor) := by
  let tests := checks D T w L H n
  obtain ⟨ω,_,hb⟩ := exists_table tests (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    full_mass (by positivity) hδ
  refine ⟨ω,badWords tests δ ω,hb,?_⟩
  intro x hx a fixed i
  refine endpoint _ _ _ _ _ (orders (D x a)) (orders_law (D x a)) fixed ω hn hδ ?_ i
  exact fun j hj => hx (mem_filter.mpr ⟨mem_univ x, ⟨a,j⟩, hj⟩)

def trial [Nonempty W] (n : ℕ) : SeedDecay.Trial where
  Ω := Entries Ω G R r n
  law := uniform
  nonnegative _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  normalized := full_mass
  W := W
  positive := Fintype.card_pos
  J x := Σ a, Off (T x a)
  d := n
  h := ↑(w + 1 : ℕ)
  band := by positivity
  tests := checks D T w L H n

theorem count_bound [Nonempty W] (n : ℕ) (B : ℕ) (hp : ∀ x, Fintype.card (P x) ≤ B) :
    (trial D T w L H n).averageTests ≤ ↑(B * (r*K) : ℕ) := by
  have hh' (x : W) : Fintype.card (Σ a, Off (T x a)) ≤ B * (r*K) := by
    rw [Fintype.card_sigma]
    have hh (a : P x) : Fintype.card (Off (T x a)) ≤ r*K := by
      have hh := Fintype.card_le_of_injective (fun j : Off (T x a) => j.val) Subtype.val_injective
      have he : Fintype.card (Index r K) = r*K := by simp [Index]
      exact hh.trans_eq he
    refine (sum_le_sum (fun a _ => hh a)).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hp x)
  exact SeedDecay.Trial.average_le _ fun x => Nat.cast_le.mpr (hh' x)

#print axioms orders_law
#print axioms simultaneous
#print axioms count_bound
end Dasef.Orient
