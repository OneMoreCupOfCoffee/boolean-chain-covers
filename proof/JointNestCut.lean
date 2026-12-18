import JointNestRead
import PrefixCuts

/-! For distinct cuts, compatible fillings already have nested physical
cut sets. For equal cuts, only the local rows at that cut must nest. -/
noncomputable section
namespace Dasef.Joint
open Layout Words Corner Realization

variable {G R A : Type} {n r K : ℕ}

theorem choose_mono {f : ℕ} {c i j : Fin r} {P Q : Finset (Fin f)} {u : Fin f}
    (hij : i ≤ j) (h : i = j → c = i → P ⊆ Q)
    (hp : (chooseLetter c P u).val ≤ i.val) : (chooseLetter c Q u).val ≤ j.val := by
  by_cases hu : u ∈ Q
  · simp only [chooseLetter,ite_eq_left hu,left,Fin.val_castSucc]
    unfold chooseLetter at hp
    split at hp <;> simp only [left,right,Fin.val_castSucc,Fin.val_succ] at hp <;> omega
  · simp only [chooseLetter,ite_eq_right hu,right,Fin.val_succ]
    unfold chooseLetter at hp
    split at hp
    next hP =>
      simp only [left,Fin.val_castSucc] at hp
      by_contra hn
      have he : i = j := by omega
      have hc : c = i := by omega
      exact hu (h he hc hP)
    next =>
      simp only [right,Fin.val_succ] at hp
      omega

variable (d : Plan (Fin n) (Index r K) G R A r) (hc : ∀ i, d.cut i = i.1)
    {x y : Word n r} {i j : Fin r}

include hc in
theorem cut_forward (hx : Compatible d x) (hy : Compatible d y) (hij : i ≤ j)
    (h : i = j →
      (∀ k, mainView d x (i,k) ⊆ mainView d y (i,k)) ∧
        ∀ z, markView d x (i,z) ⊆ markView d y (i,z)) :
    Prefix.cut x i ⊆ Prefix.cut y j := by
  intro u hu
  rw [Prefix.mem_cut] at hu ⊢
  rcases site_cases d u with ⟨⟨m,z⟩,v,rfl⟩|⟨⟨m,k⟩,v,rfl⟩|⟨a,rfl⟩
  · rw [hx.marker_letter] at hu
    rw [hy.marker_letter]
    refine choose_mono hij ?_ hu
    intro he hmi
    change m = i at hmi
    subst m
    exact (h he).2 z
  · rw [hx.main_letter,hc] at hu
    rw [hy.main_letter,hc]
    refine choose_mono hij ?_ hu
    intro he hmi
    change m = i at hmi
    subst m
    exact (h he).1 k
  · rw [hx.frozen] at hu
    rw [hy.frozen]
    exact hu.trans hij

#print axioms choose_mono
#print axioms cut_forward
end Dasef.Joint
