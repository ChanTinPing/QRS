module

public import RemovalTerminalLawEarlyTrackingBFLRoleChronologicalScale
public import RemovalTerminalLawEarlyTrackingBFLRoleBoxBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw

theorem bflRole_inherited_matched_box_budget
    (A B F F' S σr q r η δ ε : ℝ)
    (hA : 0≤A) (hF : 0≤F) (hF' : 0≤F')
    (hq : 0≤q) (hr : 0≤r) (hη : 0≤η)
    (hAB : A≤2*B) (hScale : B*F=S) (hScale' : q*F'=F)
    (hδ : δ≤η*F) (hε : ε≤η*F') (hX : σr≤η*S) :
    A*r*δ+q*(A*r*ε)+r*σr≤5*r*η*S := by
  have h1 : A*r*δ≤2*B*r*(η*F) := by
    calc
      _ ≤ A*r*(η*F) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hr) (by positivity)
  have h2 : q*(A*r*ε)≤q*(2*B*r*(η*F')) := by
    refine mul_le_mul_of_nonneg_left ?_ hq
    calc
      _ ≤ A*r*(η*F') := mul_le_mul_of_nonneg_left hε (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hr) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hX hr
  calc
    _ ≤ 2*B*r*(η*F)+q*(2*B*r*(η*F'))+r*(η*S) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by
      rw [show q*(2*B*r*(η*F'))=2*B*r*η*(q*F') by ring,hScale']
      rw [show 2*B*r*(η*F)+2*B*r*η*F=4*r*η*(B*F) by ring,hScale]
      ring

end JSP960.RemovalTerminalLaw
