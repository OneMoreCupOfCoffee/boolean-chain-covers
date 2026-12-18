import StockRate
import WordExperiment

/-! Appendix B, §2 applied to the physical counts before selecting a history.
No averaging, independence or feasibility of a sample path is assumed. -/
noncomputable section
namespace Dasef.Stock
open Finset Drift Corner Filter Layout Realization Words BandShift Dasef.Path
open scoped Classical

variable {r K n : ℕ} {A G R : Type} [AddCommGroup A] [DecidableEq A]

def sites (reg : Fin n → Region r A G R) (z : Tag r A) :=
  (univ.filter fun x => reg x = .inl z).card

def Regular (reg : Fin n → Region r A G R) (observed : Fin n → Letter r) : Prop :=
  ∀ z : Tag r A, ∀ c : Letter r,
    |((univ.filter fun x => reg x = .inl z ∧ observed x = c).card:ℝ) -
      (sites reg z:ℝ) / ((r:ℝ)+1)| ≤ (sites reg z:ℝ) / scale n

theorem history (d : Plan (Fin n) (Index r K) G R A r) (t : Fin r → Fin K)
    (H : Fin r → Fin K → A) (h : Regular d.region d.target)
    (hs : ∀ z, (K:ℝ)*scale n ≤ sites d.region z) (hx : 4*((r:ℝ)+1) ≤ scale n) :
    enough d t H ∧ ∀ z, let M := marks d t H z
      ∀ j < M.u, rate r n * ((M.b + M.u - j : ℕ) : ℝ) ≤ ((M.a - j : ℕ) : ℝ) := by
  have switch {p : Fin n → Prop} {a b : DecidablePred p} {s : ℕ}
      (hh : |((@Finset.filter _ p a univ).card : ℝ) - (s:ℝ)/((r:ℝ)+1)| ≤ (s:ℝ)/scale n) :
      |((@Finset.filter _ p b univ).card : ℝ) - (s:ℝ)/((r:ℝ)+1)| ≤ (s:ℝ)/scale n := by
    rw [Subsingleton.elim b a]
    exact hh
  have counts (z : Tag r A) (c : Letter r)
      (dec : DecidablePred (fun x => d.region x = .inl z ∧ d.target x = c)) :
      |((@Finset.filter _ (fun x => d.region x = .inl z ∧ d.target x = c) dec univ).card : ℝ)
        - (sites d.region z:ℝ) / ((r:ℝ)+1)| ≤ (sites d.region z:ℝ) / scale n := by
    exact switch (h z c)
  have both (z : Tag r A) :
      let M := marks d t H z
      M.u ≤ M.a ∧ M.v ≤ M.b ∧ ∀ j < M.u,
        rate r n * ((M.b + M.u - j : ℕ) : ℝ) ≤ ((M.a - j : ℕ) : ℝ) := by
    dsimp only
    unfold marks
    rw [d.smaller,d.larger]
    refine Stock.compare (by positivity) hx (hs z) (counts z (left z.1) _) (counts z (right z.1) _) ?_ ?_
    · change earlierCount (H z.1) (t z.1) z.2 ≤ K
      exact (card_filter_le _ _).trans ((card_range _).le.trans (t z.1).isLt.le)
    · change times H z.1 z.2 (t z.1).val (K-1-(t z.1).val) ≤ K
      exact (card_filter_le _ _).trans ((card_range _).le.trans (by omega))
  exact ⟨(enough_iff d t H).mpr ⟨fun z => (both z).1,fun z => (both z).2.1⟩,
    fun z => (both z).2.2⟩

theorem regularity (r K : ℕ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ rate r n ∧ rate r n ≤ 1 ∧
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ D * seedCount n →
      ∀ {A G R : Type} [AddCommGroup A] [DecidableEq A]
        (reg : Fin n → Region r A G R) (observed : Fin n → Letter r),
        (∀ z, regionSize n ≤ m * (sites reg z + 1)) → Regular reg observed →
        ∀ (d : Plan (Fin n) (Index r K) G R A r), d.region = reg → d.target = observed →
        ∀ (t : Fin r → Fin K) (H : Fin r → Fin K → A),
          enough d t H ∧ ∀ z, let M := marks d t H z
            ∀ j < M.u, rate r n * ((M.b + M.u - j : ℕ) : ℝ) ≤ ((M.a - j : ℕ) : ℝ) := by
  filter_upwards [stock_size K hD,scale_limit.eventually
    (eventually_ge_atTop (4*((r:ℝ)+1)))] with n hs hx
  have hn : 0 < scale n := lt_of_lt_of_le (by positivity) hx
  refine ⟨sub_nonneg.mpr ((div_le_one hn).mpr hx),
    sub_le_self _ (by positivity),?_⟩
  intro m hm hm' A G R _ _ reg observed hb h d he ho t H
  subst reg observed
  exact history d t H h (fun z => hs m _ hm hm' (hb z)) hx

#print axioms history
#print axioms regularity
end Dasef.Stock
