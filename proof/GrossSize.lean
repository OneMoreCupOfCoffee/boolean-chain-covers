import StockStamp
import BufferSize

/-! Every tested row has enough positions for the common lower-tail
test. Untested remainder sites need no lower bound. -/
noncomputable section
namespace Dasef.Gross
open Finset Corner Filter Layout Drift
open scoped Classical

variable {r n K : ℕ} {A : Type}

abbrev Key (r K : ℕ) (A : Type) := (Corner.Group K × Fin r) ⊕ Tag r A
def location : Key r K A → Region r A (Corner.Group K) (Fin r)
  | .inl b => .inr (.inl b)
  | .inr z => .inl z

def row (reg : LayoutMap n r K A) (j : Key r K A) :=
  univ.filter fun k => reg k = location j

theorem distinct : Function.Injective (location (r:=r) (K:=K) (A:=A)) := by
  rintro (a|a) (b|b) <;> simp [location]

theorem few [Fintype A] (reg : LayoutMap n r K A)
    (hx : 0 < scale n) (hrows : ∀ j, scale n ^ 3 ≤ ((row reg j).card:ℝ)) :
    Fintype.card (Key r K A) ≤ n := by
  have h (j : Key r K A) : (row reg j).Nonempty := by
    exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) (hrows j)))
  choose f hf using h
  have he (j) : reg (f j) = location j := (mem_filter.mp (hf j)).2
  have hi : Function.Injective f := fun a b hab =>
    distinct ((he a).symm.trans ((congrArg reg hab).trans (he b)))
  exact (Fintype.card_le_of_injective f hi).trans_eq (Fintype.card_fin _)

theorem ordinary {B : ℕ} (hr : 0 < r) (hb : 0 < B) :
    ∀ᶠ n in atTop, scale n ^ 3 ≤ (blockSize r B n : ℝ) := by
  have ht := (tendsto_pow_atTop (by decide : 17 ≠ 0)).comp scale_limit
  filter_upwards [block_bounds hr hb,ht.eventually
    (eventually_ge_atTop (↑(2*r*B:ℕ):ℝ))] with n hn hx
  have he : scale n ^ 20 = n := Buffer.twenty n
  have hl : (n:ℝ) ≤ (↑(2*r*B:ℕ):ℝ) * blockSize r B n := by exact_mod_cast hn.1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by positivity : 0 < 2*r*B))
  calc
    _ ≤ scale n ^ 17 * scale n ^ 3 := mul_le_mul_of_nonneg_right hx (by unfold scale; positivity)
    _ = (n:ℝ) := by rw [← pow_add]; exact he
    _ ≤ _ := hl

theorem tagged (hK : Speed.Large r K) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, regionSize n ≤ Stamp.modulus r K n * (j+1) →
      scale n ^ 3 ≤ (j:ℝ) := by
  have hb := Speed.bucket_pos hK
  have hd : 0 < Stamp.multiplier r K := by unfold Stamp.multiplier; positivity
  filter_upwards [reserve (by norm_num : (0:ℝ) < 2) hd,
    scale_limit.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with n h hx hn
  intro j hj
  have hp : 0 < (Stamp.modulus r K n:ℝ) := Nat.cast_pos.mpr (Stamp.alphabet hK hn)
  have he : (Stamp.modulus r K n:ℝ) ≤ Stamp.multiplier r K * seedCount n := by
    rw [Stamp.modulus,Stamp.multiplier,Nat.cast_mul]
  have hs := (h.2.2.2.2.2 _ hp.le he).2
  have ht : (regionSize n:ℝ) ≤ (Stamp.modulus r K n:ℝ) * (j+1) := by exact_mod_cast hj
  have hl : 2 * scale n ^ 3 ≤ (j:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ hp
    exact (show (Stamp.modulus r K n:ℝ) * (2 * scale n ^ 3) =
      2 * (scale n ^ 3 * Stamp.modulus r K n) by ring).le.trans (hs.trans ht)
  linarith [one_le_pow₀ (n:=3) hx]

private theorem same_filter {α : Type} (p : α → Prop) (u : Finset α)
    (a b : DecidablePred p) : @Finset.filter α p a u = @Finset.filter α p b u := by
  rw [Subsingleton.elim a b]

theorem sizes (hr : 0 < r) (hK : Speed.Large r K) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A],
      Fintype.card A = Stamp.modulus r K n → ∀ (reg : LayoutMap n r K A),
      (∀ j, (pool reg j).card = blockSize r (buckets K) n) →
      ∀ (s : Option (Fin r) → ℕ) (labels : ∀ j, Fin (s (some j)) → A)
      (e : Layers.Sites s ≃ Fin n), (∀ j, s (some j) = regionSize n) →
      Fibre.Balanced s labels → (∀ x, Stamp.residue reg (e x) = Fibre.tag s labels x) →
      ∀ j, scale n ^ 3 ≤ ((row reg j).card:ℝ) := by
  filter_upwards [ordinary hr (Speed.bucket_pos hK),tagged hK] with n hb ht
  intro A _ _ _ hc reg hsize s labels e hs hbal he
  rintro (b|z)
  · have eq : (row reg (.inl b)).card = blockSize r (buckets K) n :=
      hsize (b,b.2)
    rw [eq]
    exact hb
  · have hz := Stock.balanced_size reg s labels e hs hbal he z
    rw [hc] at hz
    have hrw : (row reg (.inr z)).card = Stock.sites reg z := by
      unfold Stock.sites
      apply congrArg Finset.card
      unfold row
      exact same_filter (fun k => reg k = .inl z) univ _ _
    rw [hrw]
    exact ht _ hz

#print axioms distinct
#print axioms few
#print axioms ordinary
#print axioms tagged
#print axioms sizes
end Dasef.Gross
