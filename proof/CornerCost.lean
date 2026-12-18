import CornerCell
import CornerPool
import CornerScale

/-! The price of discarded safe skeletons. The earlier event can depend
on the observed group tuple, but each input probability is unconditional. -/
noncomputable section
namespace Dasef.Corner
open Finset Real Conditional Chains
open scoped Classical

theorem union_bound {W G : Type} [Fintype W] [Fintype G]
    (F : G → W → Prop) {p : ℝ}
    (h : ∀ g, (∑ w, if F g w then (1 : ℝ) else 0) ≤ p) :
    (∑ w, if ∃ g, F g w then (1 : ℝ) else 0) ≤ Fintype.card G * p := by
  have hp (w : W) (g : G) : 0 ≤ if F g w then (1:ℝ) else 0 := by split <;> norm_num
  calc
    _ ≤ ∑ w, ∑ g, if F g w then (1:ℝ) else 0 := by
      refine sum_le_sum fun w _ => ?_
      split
      next h' =>
        obtain ⟨g,hg⟩ := h'
        have ht := single_le_sum (s := univ) (fun j _ => hp w j) (mem_univ g)
        rw [ite_eq_left hg] at ht
        exact ht
      next => exact sum_nonneg fun g _ => hp w g
    _ ≤ ∑ _g : G, p := by rw [sum_comm]; exact sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

variable {C J A : Type} [Fintype C] [DecidableEq C] [Fintype J] [Fintype A]
    {r n s K : ℕ}

abbrev Face (r : ℕ) := Fin r → Bool

set_option maxHeartbeats 650000 in
theorem exceptional (B : A → Fin r → Band)
    (m : Face r → C → ℕ) (put : ∀ c, Corners B c ↪ Row n (m c))
    (S : J → Finset (Fin n)) (x y : J → C)
    (hs : ∀ j, (S j).card = s) (hn : 0 < n) (hr : 1 ≤ r)
    (hm : ∀ c, ∑ z, m c z = n)
    (hc : ∀ c j, s ≤ m c (y j)) (hc' : ∀ c j, s + m c (x j) ≤ n)
    {t u v T Z M p : ℝ} (ht : 1 ≤ t) (hu : 0 < u) (hv : 0 < v)
    (hus : (s:ℝ) = u^2) (hvn : (n:ℝ) = v^2) (huv : u ≤ v)
    (hlarge : t^4 ≤ u) (hbig : 8 ≤ u)
    (hmarg : ∀ c j, (m c (y j) : ℝ) - m c (x j) ≤ 2*t^4*v)
    (hk : (K : ℝ) = t^16) (hT : 0 ≤ T) (hZ : 0 < Z)
    (hsize : n ≤ 2 * r * ⌈t^20⌉₊ * s)
    (hw : ∀ a i, (B a i).w = ⌊2*T*v/K⌋₊ - 1)
    (hz : ∀ a i, s ≤ Z*((B a i).k+1))
    (htop : 2*r*Z*(4*r*T)*(4+2*(4*r*T)) ≤ t)
    (hgap : ∀ c a i z, ∃ j, gap (S j) (x j) (y j) (put c ⟨a,z⟩).1 =
      (B a i).f - 2*(rank (B a i) (c i) : ℝ))
    (hM : ∀ c, (Fintype.card (Row n (m c)) : ℝ) ≤ M)
    (E : A → Prop) (early : (Fin r → Fin ⌈t^20⌉₊) → Row n (m (fun _ => false)) → Prop)
    (he : ∀ a, E a → ∀ z, ∃ g, early g (put _ ⟨a,z⟩))
    (hp : ∀ g, (∑ w, if early g w then (1:ℝ) else 0) ≤ M*p) :
    bill B E (1/t) ≤ (1+1/t) * ((⌈t^20⌉₊ : ℝ)^r * (M*p) +
      2^r * (M * (2*Fintype.card J*exp (-(t^8/56))))) := by
  have ht0 : 0 < t := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hθ : 1/t ≤ 1 := (div_le_one ht0).mpr ht
  have hγ : 1/(2*(r:ℝ)*t) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hmul : (Fintype.card (Fin r) : ℝ)*(1/(2*r*t)) ≤ (1/t)/2 := by
    rw [Fintype.card_fin]; exact le_of_eq (by field_simp)
  have hwidth := rounded ht hk hT hv.le hvn hu hus hr hsize
  have hs' (a : A) (i : Fin r) : narrow (B a i) (4*t^4*u) (1/(2*r*t)) := by
    apply narrow_scale (B a i) hr' ht hu hZ (H := 4*r*T) (by positivity) htop
    · rw [hw]; exact hwidth
    · rw [← hus]; exact hz a i
  have hlow := union_bound early hp
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hlow
  let event (c : Face r) (w : Row n (m c)) := ∃ j, 4*t^4*u < gap (S j) (x j) (y j) w.1
  let : ∀ c, DecidablePred (event c) := fun c => by unfold event; infer_instance
  have hevent (c : Face r) : (∑ w, if event c w then (1:ℝ) else 0) ≤
      M * (2 * Fintype.card J * exp (-(t^8/56))) :=
    (pool_scaled S (m c) x y hs hn (hm c) (hc c) (hc' c) ht hu hv hus hvn huv
      hlarge hbig (hmarg c)).trans (mul_le_mul_of_nonneg_right (hM c) (by positivity))
  have hwit (c : Face r) (a : A) (h : ∃ j, ¬ balanced (B a j) (c j) (4*t^4*u))
      (z : Choices (B a) c) : event c (put c ⟨a,z⟩) := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := hgap c a i z
    exact ⟨j, by rw [hj]; exact lt_of_not_ge hi⟩
  simpa only [Fintype.card_fin] using
    cell B put E (fun w => ∃ g, early g w) event (by positivity) hγ
      (by positivity) hθ (by positivity) hmul hs' he hwit hlow hevent

#print axioms union_bound
#print axioms exceptional
end Dasef.Corner
