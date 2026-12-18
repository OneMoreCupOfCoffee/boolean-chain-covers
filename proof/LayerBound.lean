import Bridge
import Window
import Typical

/-! End-to-end finite estimate on an entire letter-count layer. This
specialization obtains the mass hypotheses by translating the good set
and applying the actual finite-population variance estimate. -/
noncomputable section
namespace Dasef.LayerBound
open Finset Projection Bridge Geometry Gaussian Moments Combine Curvature Real

section Transfer
variable {I Q : Type} [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q]

def lost (Q : Type) [Fintype Q] (size : Option I → ℕ) (u : ℝ) : ℝ :=
    (Fintype.card Q : ℝ) * ↑(∑ b, size b : ℕ) / u^2

theorem transfer (size : Option I → ℕ) (m m' : Q → ℕ)
    (hm : ∑ q, m' q = ∑ b, size b) {u : ℝ} (hu : 0 < u)
    (d : Support.State I Q) (μ W : Geometry.Index I Q Q → ℝ)
    (hd : Support.Shift m m' d)
    (hlo : ∀ j, W j + |(d j : ℝ)| ≤ μ j)
    (hcenter : ∀ j, u + |Typical.centerState size m' j - μ j| + |(d j : ℝ)| ≤ W j) :
    (∑ x ∈ Window.window (Support.states size m) μ W,
     exp (-potential (TableMass.offset size) Geometry.sign (x+d))) ∈
       Set.Icc (1 - lost Q size u) 1 := by
  exact Window.shift_mass (Support.states size m) (Support.states size m')
    (fun x => exp (-potential (TableMass.offset size) Geometry.sign x)) d μ W
    (Typical.centerState size m') u (lost Q size u)
    (fun _ => (exp_pos _).le) (Support.normalized size m' hm) (Typical.mass size m' hm hu)
    hlo hcenter (fun _ => Support.shift hd) (fun _ => Support.unshift hd)

end Transfer

variable {G D R P S Q ι : Type} [Fintype S] [DecidableEq S]
    [Fintype G] [Fintype D] [Fintype R] [Fintype P] [Fintype Q] [DecidableEq Q]
    [Nonempty G] [Nonempty R] [DecidableEq G] [DecidableEq D] [DecidableEq R]
    [Fintype ι] [DecidableEq ι]
    {M : P → S → Type} [∀ p i, Fintype (M p i)] [∀ p, Nonempty (Assignment G R (M p))]

theorem layer_tail
    (V : Finset ι) {m : ℕ} (hm : 0 < m) (hV : V.card = 2 * m)
    (q : P → ℝ) (hq : ∑ p, q p = 1) (hq₀ : ∀ p, 0 ≤ q p)
    (w : ∀ p, (Σ i, M p i) → Q → ℤ) (u : Q → ℤ)
    (hu : ∀ p, ∑ i, w p i = u)
    (L : ℝ) (hL : 0 < L) (z : Q → ℝ) (hz : ∀ j, 0 < z j)
    {A : ℝ} (hA : 0 ≤ A) (hW : ∀ p i, ‖normalized L w p i‖ ≤ A)
    {r C B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hmean : |‖displacement (Block G D R) L u‖ ^ 2 * Fintype.card D / Fintype.card G| ≤ C * r)
    (hvar : (Fintype.card S : ℝ) * (4 * Fintype.card R * A ^ 2) ^ 2 ≤ B * r ^ 2)
    (size : Option (Block G D R) → ℕ) (marg : Q → ℕ)
    (htot : ∑ j, marg j = ∑ b, size b)
    (ρ : J G D R Q → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hwin : ∀ j, 2 * ρ j ≤ Geometry.mean L z j)
    {H δ τ W ε : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hε : 0 < ε)
    (hd : ∀ a j, |(step G D R w a j : ℝ)| ≤ H)
    (hbudget : ∀ a b, budget (Geometry.mean L z) ρ (step G D R w a) (step G D R w b) ≤ δ)
    (hmax : ∀ T ⊆ V, ∀ a : ι → Draw G R M,
       exp (cross ((vectors G D R (normalized L w)) ∘ a) T) ≤ W)
    (hshift : ∀ T ⊆ V, ∀ a : ι → Draw G R M,
       let d := ∑ i ∈ T, step G D R w (a i)
       ∃ m' : Q → ℕ, (∑ j, m' j = ∑ b, size b) ∧ Support.Shift marg m' d ∧
         ∀ j, |(d j : ℝ)| ≤ V.card * H ∧
          τ + |Typical.centerState size m' j - Geometry.mean L z j| + |(d j : ℝ)| ≤
             ρ j - ((V.card : ℝ) + 2) * H) :
    let F := Support.states size marg
    let b := TableMass.offset size
    let η := lost Q size τ
    (∑ x ∈ F, if (∑ s, weights G R M q s *
        Transport.ratio (energy G D R Q b) x (step G D R w s)) ≤ 1 - ε
        then exp (-energy G D R Q b x) else 0) ≤
      (cost V * (r ^ m * cap V C B) + 2 ^ V.card *
        (W * (η + (exp ((V.card : ℝ)^2 * δ) - 1)))) / ε ^ (2*m) + η := by
  classical
  intro F b η
  let widths := fun j => ρ j - ((V.card : ℝ) + 2) * H
  let good := Window.window F (Geometry.mean L z) widths
  let f := fun x => exp (-energy G D R Q b x)
  have hs (T : Finset ι) (hT : T ⊆ V) (a : ι → Draw G R M) :
      (∑ x ∈ good, f (x + ∑ i ∈ T, step G D R w (a i))) ∈ Set.Icc (1-η) 1 := by
    obtain ⟨m',hm',ht,hw⟩ := hshift T hT a
    apply transfer size marg m' hm' hτ _ (Geometry.mean L z) widths ht
    · intro j
      unfold widths
      linarith [(hw j).1, hwin j, hρ j]
    · exact fun j => (hw j).2
  have hqne : Nonempty P := by
    by_contra! hn
    simp at hq
  obtain ⟨p⟩ := hqne
  obtain ⟨a⟩ := (inferInstance : Nonempty (Assignment G R (M p)))
  have hempty := (hs ∅ (empty_subset _) (fun _ => ⟨p,a⟩)).1
  simp only [sum_empty, add_zero] at hempty
  have hη : 0 ≤ η := by unfold η lost; positivity
  have hlocal := finite_injection_bound V hm hV q hq hq₀ w u hu L hL z hz
    hA hW hr hr1 hc hb hmean hvar good b ρ hρ hwin hH hδ hη hε
    (fun _ hx => (mem_filter.mp hx).2) hd hbudget hmax hs
  exact Window.complete f (fun _ => (exp_pos _).le) (Support.normalized size marg htot)
    (filter_subset _ _) hempty _ hlocal

#print axioms transfer
#print axioms layer_tail
end Dasef.LayerBound
