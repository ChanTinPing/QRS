module

public import BookPrivateCavitySameMStaticTrueDegreeGateSharpClosedHit
public import BookPrivateCavitySameMStaticTrueDegreeGateOffPath
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type}

/-- Exact relative error for one marked-path clock call after removing
a small selected list. This compares regular survival products, never
dividing by the mass of a possibly forced zero-time gate. -/
theorem degree_gate_relative_cavity_factor (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow,(E×T)→ℝ)) (h t η ρ : ℝ) (e : E) (D : Finset T)
    (hD : D⊆C.offers e) (hρ : 0≤ρ)
    (hSmall : (D.card:ℝ)*ρ≤1/2)
    (hHit : ∀ q∈C.offers e,0≤degreeGateNormalHit M h e q t ∧ degreeGateNormalHit M h e q t≤ρ)
    (hBase : Real.exp (-η)≤Real.exp t*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) t ∧
      Real.exp t*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) t≤Real.exp η)
    (hρ1 : ρ≤1) :
    let off := (by
      letI : DecidableEq T := Classical.decEq T
      exact degreeGateRegularProduct ((C.offers e)\D) (degreeGateNormalHit M h e) t : ℝ)
    let δ := (1+2*(D.card:ℝ)*ρ)*Real.exp η-1
    |off-Real.exp (-t)| ≤ δ*Real.exp (-t) := by
  intro off δ
  let Q := Real.exp (-t)
  let full := degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) t
  have hQ : 0<Q := Real.exp_pos _
  have hQQ : Real.exp t*Q=1 := by dsimp [Q]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hLow : Real.exp (-η)*Q≤full := by
    have H := mul_le_mul_of_nonneg_right hBase.1 hQ.le
    change Real.exp (-η)*Q≤(Real.exp t*full)*Q at H
    rwa [mul_right_comm,hQQ,one_mul] at H
  have hHigh : full≤Real.exp η*Q := by
    have H := mul_le_mul_of_nonneg_right hBase.2 hQ.le
    change (Real.exp t*full)*Q≤Real.exp η*Q at H
    rwa [mul_right_comm,hQQ,one_mul] at H
  obtain ⟨hOffLo,hOffUp⟩ := degree_gate_remove_regular_factors (C.offers e) D hD
    (fun q=>degreeGateNormalHit M h e q t) ρ
    (fun q hq=>⟨(hHit q hq).1,(hHit q hq).2.trans hρ1⟩)
    (fun q hq=>(hHit q (hD hq)).2) hSmall
  have hK : 0≤2*(D.card:ℝ)*ρ := by positivity
  have hδ : η≤δ := by
    have hExp := Real.add_one_le_exp η
    have hMore := mul_nonneg hK (Real.exp_pos η).le
    dsimp [δ]
    linarith
  apply abs_le.mpr
  constructor
  · have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-η)) hQ.le
    have H' := mul_le_mul_of_nonneg_right hδ hQ.le
    change full≤off at hOffLo
    change -(δ*Q)≤off-Q
    linarith only [H,H',hLow,hOffLo]
  · have hU := mul_le_mul_of_nonneg_left hHigh (show 0≤1+2*(D.card:ℝ)*ρ by linarith)
    change off≤(1+2*(D.card:ℝ)*ρ)*full at hOffUp
    change off-Q≤δ*Q
    dsimp [δ]
    nlinarith only [hU,hOffUp]

end
end JSP960.BookPrivateCavity
