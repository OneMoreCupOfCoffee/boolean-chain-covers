import BlockPath
import BandShift

/-! A single word of the tile identifies the required endpoint in every
noncurrent block and the unique chain in each current block. -/
noncomputable section
namespace Dasef.Path
open Finset Designation BandShift
variable {K : ℕ}

/-- Use the actual smaller-letter set, including all of its positions. -/
def identify (p : Block) (b t : Fin K) (Y : Finset (Fin p.f)) : Request p.f p.c :=
  if b < t then .earlier Y else if t < b then .later Y else .current (p.owner Y)

theorem identified (p : Block) (b t : Fin K) (Y : Finset (Fin p.f))
    (h : p.request = identify p b t Y) : Requested p b t := by
  unfold Requested
  rw [h]
  unfold identify
  by_cases hl : b < t
  · simp [hl]
  by_cases hr : t < b
  · simp [hl,hr]
  have he : b = t := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
  simp [he]

def matchesTile (p : Block) (b t : Fin K) (Y : Finset (Fin p.f)) (s : Pick p) : ℝ :=
  if b < t then (if s.2.2 = Y then 1 else 0)
  else if t < b then (if s.2.1 = Y then 1 else 0)
  else if s.1 = p.owner Y then 1 else 0

theorem hit_iff (p : Block) (b t : Fin K) (Y : Finset (Fin p.f))
    (h : p.request = identify p b t Y) (s : Pick p) :
    matchesTile p b t Y s = p.hit s.1 s.2.1 s.2.2 := by
  unfold matchesTile Block.hit
  rw [h]
  unfold identify
  by_cases hb : b < t
  · simp [hb]
  by_cases ht : t < b <;> simp [hb, ht]

variable {r : ℕ} (p : Fin r × Fin K → Block) (t : Fin r → Fin K)
    (target : BlockState p)

def tileDraw (Y : BlockState p) : ℝ :=
  if ∀ i, (Y i).card = (p i).k then
    ∑ s, joint p s * ∏ i, matchesTile (p i) i.2 (t i.1) (target i) (s i)
  else 0

theorem tileDraw_law (h : ∀ i, (p i).request = identify (p i) i.2 (t i.1) (target i))
    (Y : BlockState p) : tileDraw p t target Y = ∏ i, (p i).mass (Y i) := by
  rw [← main_law]
  unfold tileDraw mainDraw
  simp only [hit_iff _ _ _ _ (h _)]

/-- Every selected block can start at k. The nonnegativity check is
essential, since subtraction in naturals truncates at zero. -/
theorem start_count (n prior k : ℕ) (h : prior ≤ n) (hk : k = n-prior) :
    n = k + prior := by omega

#print axioms identified
#print axioms hit_iff
#print axioms tileDraw_law
#print axioms start_count
end Dasef.Path
