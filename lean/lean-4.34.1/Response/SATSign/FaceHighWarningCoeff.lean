module

public import Response.SATSign.FaceHighOpposite
@[expose] public section

namespace Response.SATSign
open Finset Set MeasureTheory
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def highCommonK (a b : UnitInterval) : ℝ := a.val*b.val/W a.val b.val
noncomputable def highCommonV (a b : UnitInterval) : ℝ := a.val*(1-b.val)/W a.val b.val

theorem highCommonV_nonneg (a b : UnitInterval) : 0≤highCommonV a b :=
  div_nonneg (mul_nonneg a.property.1 (sub_nonneg.2 b.property.2)) (alive a b).property.1

theorem highCommonV_lt_one (a b : UnitInterval) (hb : 0<b.val) : highCommonV a b<1 := by
  apply (div_lt_one (warning_surv_sum_pos a.property b.property (.inr hb))).2
  nlinarith only [hb]

theorem highCommonK_nonneg (a b : UnitInterval) : 0≤highCommonK a b :=
  div_nonneg (mul_nonneg a.property.1 b.property.1) (alive a b).property.1

theorem highOppRead_coefficient (a b s : UnitInterval) (hb : 0<b.val) (T : ℕ) :
    highCommonK a b*(∑ t∈range T,((1-s.val)*highCommonV a b)^(t+1))≤
      a.val*highBlueReply (highOppRead b) (a,s) := by
  let q := (1-s.val)*highCommonV a b
  have hz : 0≤1-s.val := sub_nonneg.2 s.property.2
  have hq : 0≤q := mul_nonneg hz (highCommonV_nonneg a b)
  have hq' : q<1 := (mul_le_of_le_one_left (highCommonV_nonneg a b) (sub_le_self _ s.property.1)).trans_lt
    (highCommonV_lt_one a b hb)
  have hW : 0<W a.val b.val := warning_surv_sum_pos a.property b.property (.inr hb)
  have hW' : 0<b.val+a.val*(1-(1-s.val))*(1-b.val) :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (mul_nonneg a.property.1
      (sub_nonneg.2 (sub_le_self _ s.property.1))) (sub_nonneg.2 b.property.2))
  have h : (∑ t∈range T,q^(t+1))≤q/(1-q) := by
    simp only [pow_succ',← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (warning_geometric_sum_bound hq hq' T) hq).trans (le_of_eq (by ring))
  have he : highCommonK a b*(q/(1-q))=a.val*highBlueReply (highOppRead b) (a,s) := by
    rw [highOppRead_reply]
    have d : 1-q=(b.val+a.val*(1-(1-s.val))*(1-b.val))/W a.val b.val := by
      unfold q highCommonV
      field_simp [hW.ne']
      unfold W
      ring
    rw [d,div_div_eq_mul_div]
    unfold highCommonK q highCommonV highWarning_increment
    rw [show b.val+a.val*(1-b.val)=W a.val b.val by unfold W; ring]
    let D := b.val+a.val*(1-(1-s.val))*(1-b.val)
    let E := W a.val b.val
    change (a.val*b.val/E)*(((1-s.val)*(a.val*(1-b.val)/E))*E/D)=
      a.val*(a.val*b.val*(1-b.val)*(1-s.val)/(E*D))
    have hD : D≠0 := hW'.ne'
    have hE : E≠0 := hW.ne'
    field_simp [hD,hE]
  rw [← he]
  exact mul_le_mul_of_nonneg_left h (highCommonK_nonneg a b)

end Response.SATSign
