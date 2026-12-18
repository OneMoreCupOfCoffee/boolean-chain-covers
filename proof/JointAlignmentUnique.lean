import JointPivotPath

/-! In one run with positive density the cell index already determines
a hit tile. No synchronization hypothesis is needed for this implication. -/
noncomputable section
namespace Dasef.Joint
open Layout Realization Corner
variable {n r K : ℕ} {T ε : ℝ} [NeZero (Stamp.modulus r K n)]
    {p : Gross.Prepared r K n T ε} (F : ∀ t, Central.Family p t)
    (d : Plan (Fin n) (Index r K) (Corner.Group K) (Fin r) (Decode.Alphabet r K n) r)
    (s : Index r K → Decode.Seed n) (H : Fin r → Fin K → Decode.Alphabet r K n)
    (q : Run d (Decode.width T K n) p.s.table s)

theorem tile_unique (hd : d.region = p.s.reg) (hcut : ∀ i, d.cut i = i.1)
    (hq : 0 < density d (Decode.width T K n) p.s.table s q) (hl : 0 < length T K n)
    (a : Central.Tile F) (ha : tileHit F d s H q a)
    (b : Central.Tile F) (hb : tileHit F d s H q b) (he : a.1 = b.1) : a = b := by
  obtain ⟨π,hπ⟩ := tile_order F d s H q hd hcut hq
  apply pivot_unique F hl π a b (hπ a ha) (hπ b hb) he
  rw [tile_band_hit F d s H q hd hcut a ha,tile_band_hit F d s H q hd hcut b hb,he]

#print axioms tile_unique
end Dasef.Joint
