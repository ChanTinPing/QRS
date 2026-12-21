module

public import Response.SATSign.FaceHighBlueGain
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (Law UnitInterval)
open Response.SAT

noncomputable def highOppRead (b a : UnitInterval) : ℝ :=
  b.val/(b.val+a.val*(1-b.val))

theorem highOppRead_nonneg (b a : UnitInterval) : 0≤highOppRead b a :=
  div_nonneg b.property.1 (add_nonneg b.property.1 (mul_nonneg a.property.1 (sub_nonneg.2 b.property.2)))

theorem highOppRead_le_one (b a : UnitInterval) : highOppRead b a≤1 := by
  unfold highOppRead
  by_cases hb : b.val=0
  · simp [hb]
  have hp : 0<b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb)
  exact (div_le_one (add_pos_of_pos_of_nonneg hp
    (mul_nonneg a.property.1 (sub_nonneg.2 b.property.2)))).2
    (le_add_of_nonneg_right (mul_nonneg a.property.1 (sub_nonneg.2 b.property.2)))

theorem highOppRead_antitone (b : UnitInterval) : Antitone (highOppRead b) := by
  intro a A ha
  unfold highOppRead
  by_cases hb : b.val=0
  · simp [hb]
  have hp : 0<b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb)
  exact div_le_div_of_nonneg_left b.property.1
    (add_pos_of_pos_of_nonneg hp (mul_nonneg a.property.1 (sub_nonneg.2 b.property.2)))
    (by linarith only [mul_le_mul_of_nonneg_right (show a.val≤A.val from ha) (sub_nonneg.2 b.property.2)])

theorem highOppRead_meas (b : UnitInterval) : Measurable (highOppRead b) := by
  unfold highOppRead
  fun_prop

theorem highOppRead_reply (b a m : UnitInterval) :
    highBlueReply (highOppRead b) (a,m)=highWarning_increment a.val b.val (1-m.val) := by
  by_cases hb : b.val=0
  · simp [highBlueReply,highOppRead,highWarning_increment,hb]
  have hp : 0<b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb)
  have hm : 1-m.val∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 m.property.2,sub_le_self _ m.property.1⟩
  have h := highWarning_addMark a.property.1 hp b.property.2 hm
  dsimp [highBlueReply,highOppRead,highWarning_increment,mult]
  simpa only [sub_sub_cancel] using h

theorem highOppRead_omittedCost (b x y z : UnitInterval) (hy : 0<y.val) :
    highBlueReply (highOppRead b) (mult x y,z)  ≤ invValue y*highBlueReply (highOppRead b) (x,z) := by
  by_cases hb : b.val=0
  · simp [highBlueReply,highOppRead,hb]
  have hp : 0<b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb)
  rw [highOppRead_reply,highOppRead_reply]
  exact highWarning_dropCost x.property.1 hp b.property.2
    ⟨sub_nonneg.2 z.property.2,sub_le_self _ z.property.1⟩ hy y.property.2

theorem highOppRead_gain (b : UnitInterval) (N Q : Law) {ρ : ℝ} (hρ : 0≤ρ)
    (hIQ : Integrable invValue Q.toMeasure) (hQ : ∀ᵐ x ∂Q.toMeasure,0<x.val) :
    let θ := ρ*((∫ x,invValue x ∂Q.toMeasure)-1)
    let A := pushScalar mult_cont N (highProductPoisson ρ Q)
    ρ*highBlueResponse (highOppRead b) A Q*highBluePsi θ ≤
      (∫ x,highOppRead b x ∂A.toMeasure)-(∫ x,highOppRead b x ∂N.toMeasure) :=
  highBlue_gain (highOppRead_meas b) (highOppRead_antitone b)
    (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (highOppRead_nonneg b x)]; exact highOppRead_le_one b x)
    N Q hρ hIQ hQ (highOppRead_omittedCost b)

end Response.SATSign
