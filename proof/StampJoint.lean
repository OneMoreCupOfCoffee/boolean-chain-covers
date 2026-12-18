import Stamp
import TagLayout
import Envelope

/-! One and the same rounded layout admits balanced cyclic markers,
normalized initial counts and the arbitrary-power earlier bound. -/
noncomputable section
namespace Dasef.Stamp
open Finset Filter Topology Drift Corner Words Layout Realization Envelope
open scoped Classical

def Supported (r K n : ℕ) (T p : ℝ) : Prop :=
  ∃ h : NeZero (modulus r K n), letI := h;
    ∃ (reg : LayoutMap n r K (ZMod (modulus r K n))) (start : Letter r → ℕ),
      (∀ j, (pool reg j).card = blockSize r (buckets K) n) ∧
      baseAt T n start ∧ Normalized reg start ∧
      (∀ t : Fin r → Fin K, ∃ marg : Letter r → ℕ, (∑ j, marg j = n) ∧
        Buffer.ranksAt T n t marg ∧ 0 < Fintype.card (Conditional.Row n marg) ∧
        ∀ g : Fin r → Corner.Group K, count reg t (length T K n - 1) g marg start /
          (Fintype.card (Conditional.Row n marg):ℝ) ≤ p)

theorem joint {r : ℕ} {T ε : ℝ} (hr : 0 < r) (ht : 0 < T) (a : ℕ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      0 < K ∧ 1 ≤ root K ∧ 0 < buckets K ∧ 0 < seedCount n ∧
      1-ε < lower r K n ∧ 0 < upper r K n ∧ upper r K n < 1+ε ∧
      Supported r K n T ((1/(K:ℝ))^a) ∧ Grid r K n T ε := by
  filter_upwards [Speed.eventually_large r,earlier hr ht a,exceptional hr ht hε]
    with K h hu hg
  obtain ⟨hb,ha⟩ := limits r K
  filter_upwards [hu,hg,normalize h ht,TagLayout.realize r K,exists_margins h.hk ht r,
    eventually_gt_atTop 0,ha.eventually (lt_mem_nhds (by linarith : 1-ε < 1)),
    hb.eventually (lt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds (by linarith : 1 < 1+ε))] with n hU hG hN hl hx hn hlo hp hhi
  have hM := alphabet h hn
  have hseed : 0 < seedCount n := Nat.ceil_pos.mpr (by positivity)
  let : NeZero (modulus r K n) := ⟨hM.ne'⟩
  obtain ⟨reg,s,labels,e,hsize,hs,hrows,hlabels,he⟩ := hl (ZMod (modulus r K n))
  obtain ⟨start,hs₁,hs₂⟩ := hx.1
  have hbase : baseAt T n start := ⟨hs₁,hs₂⟩
  refine ⟨h.hk,h.ht,Speed.bucket_pos h,hseed,hlo,hp,hhi,?_,hG⟩
  refine ⟨inferInstance,reg,start,hsize,hbase,
    hN (ZMod.card _) reg s labels e hs hrows hlabels
      (fun x => by rw [← he x]; unfold residue; cases reg (e x) <;> rfl) start hbase,?_⟩
  intro t
  obtain ⟨m,hm,heq⟩ := hx.2 t (fun _ => 0) (fun _ => Nat.zero_le _)
  have hrank : Buffer.ranksAt T n t m := fun j => by simpa using heq j
  refine ⟨m,hm,hrank,?_,fun g => probability hU reg hsize t g m start hm hrank hbase⟩
  rw [layer_size _ hm]
  exact Nat.multinomial_pos _ _

#print axioms joint
end Dasef.Stamp
