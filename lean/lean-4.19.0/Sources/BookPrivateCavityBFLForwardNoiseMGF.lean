module

public import BookPrivateCavityBFLForwardNoiseJump
public import RemovalTerminalLawEarlyTrackingBFLOuterMGF
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

set_option maxHeartbeats 1900000 in
/-- Two ladder losses in the same triangle deletion need not be
independent. The signed difference keeps its centred first moment and
has MGF controlled by the two actual individual jump × mean bounds. -/
theorem bflNoise_signed_centered_mgf {A : Type*} (F : Finset A) (hF : F.Nonempty)
    (L₁ L₂ : A→ℝ) (J₁ J₂ B θ : ℝ) (hJ₁ : 0<J₁) (hJ₂ : 0<J₂)
    (hL₁ : ∀ u∈F,0≤L₁ u ∧ L₁ u≤J₁) (hL₂ : ∀ u∈F,0≤L₂ u ∧ L₂ u≤J₂)
    (hsmall₁ : |(2*θ)*J₁|≤1) (hsmall₂ : |(2*θ)*J₂|≤1)
    (hB₁ : J₁*((∑ u∈F,L₁ u)/(F.card:ℝ))≤B)
    (hB₂ : J₂*((∑ u∈F,L₂ u)/(F.card:ℝ))≤B) :
    let d₁ := (∑ u∈F,L₁ u)/(F.card:ℝ);
    let d₂ := (∑ u∈F,L₂ u)/(F.card:ℝ);
    (∑ u∈F,Real.exp (θ*(-(L₁ u-d₁)+(L₂ u-d₂))))/(F.card:ℝ) ≤
      Real.exp (4*θ^2*B) := by
  let d₁ : ℝ := (∑ u∈F,L₁ u)/(F.card:ℝ)
  let d₂ : ℝ := (∑ u∈F,L₂ u)/(F.card:ℝ)
  let X (u : A) := Real.exp ((-2*θ)*(L₁ u-d₁))
  let Y (u : A) := Real.exp ((2*θ)*(L₂ u-d₂))
  let E := Real.exp (4*θ^2*B)
  have hNX : (0:ℝ)<F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have HX := bounded_average_mgf_small_jump F hF L₁ J₁ hJ₁ hL₁ (-2*θ) (by
    rwa [show -2*θ= -(2*θ) by ring,neg_mul,abs_neg])
  have HY := bounded_average_mgf_small_jump F hF L₂ J₂ hJ₂ hL₂ (2*θ) hsmall₂
  have hX : (∑ u∈F,X u)/(F.card:ℝ)≤E := by
    dsimp only [X,E,d₁]
    refine HX.trans (Real.exp_le_exp.mpr ?_)
    change J₁*(-2*θ)^2*d₁≤4*θ^2*B
    have h := mul_le_mul_of_nonneg_left hB₁ (show 0≤4*θ^2 by positivity)
    linarith only [h]
  have hY : (∑ u∈F,Y u)/(F.card:ℝ)≤E := by
    dsimp only [Y,E,d₂]
    refine HY.trans (Real.exp_le_exp.mpr ?_)
    change J₂*(2*θ)^2*d₂≤4*θ^2*B
    have h := mul_le_mul_of_nonneg_left hB₂ (show 0≤4*θ^2 by positivity)
    linarith only [h]
  have hPt (u : A) : Real.exp (θ*(-(L₁ u-d₁)+(L₂ u-d₂)))≤(X u+Y u)/2 := by
    let x := Real.exp (-θ*(L₁ u-d₁))
    let y := Real.exp (θ*(L₂ u-d₂))
    have hxx : X u=x^2 := by unfold X x; rw [pow_two,← Real.exp_add]; congr 1; ring
    have hyy : Y u=y^2 := by unfold Y y; rw [pow_two,← Real.exp_add]; congr 1; ring
    have hxy : Real.exp (θ*(-(L₁ u-d₁)+(L₂ u-d₂)))=x*y := by
      unfold x y
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hxx,hyy,hxy]
    nlinarith [sq_nonneg (x-y)]
  dsimp only
  calc
    _ ≤ (∑ u∈F,(X u+Y u)/2)/(F.card:ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hPt u) hNX.le
    _ = ((∑ u∈F,X u)/(F.card:ℝ)+(∑ u∈F,Y u)/(F.card:ℝ))/2 := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      ring
    _ ≤ _ := by change _≤E; linarith only [hX,hY]

end JSP960.BookPrivateCavity

