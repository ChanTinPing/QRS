module

public import Response.SAT.GTwoArms
public import Response.SATModel.Widths
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law)
open SATModel (moment)
open SATModel.Field (Box)
open SATModel.Field.Mesh (order anchors chord seek)
open SATSign (orbitRows)
variable {ρ : Law} {ν : ChannelLaw} {d : ℝ}

/-- Upper moment at j=i+1, interpolating the exact integer caps before
any rounding. The leftmost case j=1 takes the first chord at its left endpoint. -/
def nextCap (i : ℕ) := max 1 (seek (i+1) orbitRows)

def capNum (i : ℕ) :=
  let k := nextCap i
  (order k-(i+1))*SATModel.Field.Mesh.right (k-1) +
    ((i+1)-order (k-1))*SATModel.Field.Mesh.right k

def capDen (i : ℕ) :=
  let k := nextCap i
  (order k - order (k-1)) * 10^10

def exactCap (i : ℕ) : ℝ := (capNum i : ℝ)/capDen i

set_option maxHeartbeats 2000000 in
theorem cap_positions : ∀ i : Fin 400,
    order (nextCap i.val - 1) ≤ i.val + 1 ∧ i.val + 1 ≤ order (nextCap i.val) ∧
    0 < capNum i.val ∧ 0 < capDen i.val := by
  decide +kernel

theorem cap_pos (i : ℕ) (hi : i < 400) : 0 < exactCap i := by
  obtain ⟨_,_,hn,hd⟩ := cap_positions ⟨i,hi⟩
  exact div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)

theorem cap_sound (h : ρ ∈ Box) (i : ℕ) (hi : i < 400) :
    Green.coeffs ρ i ≤ exactCap i := by
  obtain ⟨hl,hu,_,hd⟩ := cap_positions ⟨i,hi⟩
  let k := nextCap i
  have hc := mul_le_mul_of_nonneg_left (chord ρ hl hu) (show (0:ℝ)≤10^10 by norm_num)
  have ha := mul_le_mul_of_nonneg_left (anchors h (k-1)).2 (Nat.cast_nonneg (order k-(i+1)))
  have hb := mul_le_mul_of_nonneg_left (anchors h k).2 (Nat.cast_nonneg ((i+1)-order (k-1)))
  change moment ρ (i+1) ≤ exactCap i
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)<capDen i)).mpr
  unfold capNum capDen
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (10:ℝ)^10 * (((order k - order (k-1) : ℕ):ℝ) * moment ρ (i+1)) ≤ _ at hc
  dsimp only [k] at ha hb hc
  linarith only [hc,ha,hb]

theorem four_box (h : ρ ∈ Box) : Shape.Four ρ := by
  have h₁ : 10^10*moment ρ 1 ≤ ((4291995953:ℕ):ℝ) := (anchors h 0).2
  have h₂ : ((2672612650:ℕ):ℝ) ≤ 10^10*moment ρ 2 := (anchors h 1).1
  have h₃ : 10^10*moment ρ 3 ≤ ((1918231269:ℕ):ℝ) := (anchors h 2).2
  have h₄ : ((1483542034:ℕ):ℝ) ≤ 10^10*moment ρ 4 := (anchors h 3).1
  norm_num at h₁ h₂ h₃ h₄
  constructor
  · change moment ρ 1 ≤ _; linarith only [h₁]
  · change _ ≤ moment ρ 2; linarith only [h₂]
  · change moment ρ 3 ≤ _; linarith only [h₃]
  · change _ ≤ moment ρ 4; linarith only [h₄]

/-- The actual scalar box and fixed point supply all 400 denominator
caps, the four moment constraints and the small-D inverse estimate. -/
theorem priced_box (hd : 0 ≤ d) (h : ρ ∈ Box) (he : scalar d ρ = ρ)
    (hn : Calibrated ρ ν) (ht : Green.Tested d ρ)
    (hf : ArmRows ρ d ν (poly exactCap 400)) :
    Reflection.Prices d (End.full ρ) ν := by
  refine priced_lists hd h.2.1 hn (four_box h) ht cap_pos (cap_sound h) ?_ hf
  rw [he]
  exact h.2.2

end Response.SAT.Frame
#print axioms Response.SAT.Frame.cap_positions
#print axioms Response.SAT.Frame.cap_sound
#print axioms Response.SAT.Frame.priced_box
