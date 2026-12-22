module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedSemigroup
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset NormedSpace
open scoped Classical BigOperators ENNReal
noncomputable section
variable {E I T : Type*} [Fintype E] [Fintype I] [Fintype T] [DecidableEq E]

def degreeGateMix (X : E→T→ℝ) : DegreeGateMixed E T := fun e=>WithLp.toLp 1 (X e)

omit [DecidableEq E] in
theorem degree_gate_mix_norm_le (X : E→T→ℝ) (R : ℝ) (hR : 0≤R) :
    ‖degreeGateMix X‖≤R ↔ ∀ e,∑ t,|X e t|≤R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  simp only [degreeGateMix,PiLp.norm_eq_of_L1,Real.norm_eq_abs]

omit [Fintype E] [DecidableEq E] in
theorem degree_gate_mix_hasDerivAt (X : ℝ→E→T→ℝ) (D : E→T→ℝ) (s : ℝ)
    (h : ∀ e t,HasDerivAt (fun u=>X u e t) (D e t) s) :
    HasDerivAt (fun t=>degreeGateMix (X t)) (degreeGateMix D) s := by
  apply hasDerivAt_pi.mpr
  intro e
  let L := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : T=>ℝ)).symm.toContinuousLinearMap
  have Hd : HasDerivAt (fun u=>X u e) (D e) s := hasDerivAt_pi.mpr (h e)
  exact L.hasFDerivAt.comp_hasDerivAt s Hd

omit [Fintype E] [Fintype T] [DecidableEq E] in
theorem degree_gate_mix_continuousOn (X : ℝ→E→T→ℝ) (A : Set ℝ)
    (h : ∀ e t,ContinuousOn (fun u=>X u e t) A) :
    ContinuousOn (fun s=>degreeGateMix (X s)) A := by
  apply continuousOn_pi.mpr
  intro e
  let L := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : T=>ℝ)).symm.toContinuousLinearMap
  have Hd : ContinuousOn (fun u=>X u e) A := continuousOn_pi.mpr (h e)
  exact L.continuous.comp_continuousOn Hd

theorem degree_gate_mixed_operator_coordinate_solve
    (A : (E→ℝ)→L[ℝ] (E→ℝ)) (z R : ℝ→E→T→ℝ)
    (y J : ℝ→I→T→ℝ) (P S α β γ δ f g : ℝ)
    (hP : 0≤P) (hS : 0≤S) (hβ : 0≤β) (hγ : 0≤γ)
    (hz : ∀ e t,ContinuousOn (fun s=>z s e t) (Icc 0 S))
    (hy : ∀ i t,ContinuousOn (fun s=>y s i t) (Icc 0 S))
    (hR : ∀ e t,ContinuousOn (fun s=>R s e t) (Icc 0 S))
    (hJ : ∀ i t,ContinuousOn (fun s=>J s i t) (Icc 0 S))
    (hz₀ : z 0=0) (hy₀ : y 0=0)
    (hzD : ∀ s∈Ioo 0 S,∀ e t,HasDerivAt (fun u=>z u e t)
      (A (fun j=>z s j t) e+R s e t) s)
    (hyD : ∀ s∈Ioo 0 S,∀ i t,HasDerivAt (fun u=>y u i t) (J s i t) s)
    (hOp : ∀ s∈Icc 0 S,‖exp (s • A)‖≤P)
    (hSrc : ∀ Z Y : ℝ, (∀ s∈Icc 0 S,‖degreeGateMix (z s)‖≤Z)→
      (∀ s∈Icc 0 S,‖degreeGateMix (y s)‖≤Y)→
      (∀ s∈Icc 0 S,‖degreeGateMix (R s)‖≤α*Z+β*Y+f)∧
      (∀ s∈Icc 0 S,‖degreeGateMix (J s)‖≤γ*Z+δ*Y+g))
    (hsmall₁ : S*δ≤1/2) (hsmall₂ : P*S*(α+2*β*S*γ)≤1/2) :
    let B := 2*P*S*(f+2*β*S*g)
    (∀ s∈Icc 0 S,‖degreeGateMix (z s)‖≤B) ∧
      (∀ s∈Icc 0 S,‖degreeGateMix (y s)‖≤2*S*(γ*B+g)) := by
  apply degree_gate_signed_coupled_flow_bound (degreeGateMixedLift A)
    (fun u=>degreeGateMix (z u)) (fun u=>degreeGateMix (R u))
    (fun u=>degreeGateMix (y u)) (fun u=>degreeGateMix (J u))
    P S α β γ δ f g hP hS hβ hγ
    (degree_gate_mix_continuousOn _ _ hz) (degree_gate_mix_continuousOn _ _ hR)
    (degree_gate_mix_continuousOn _ _ hy) (degree_gate_mix_continuousOn _ _ hJ)
    (by change degreeGateMix (z 0)=0; rw [hz₀]; rfl) (by change degreeGateMix (y 0)=0; rw [hy₀]; rfl)
  · intro s hs
    exact degree_gate_mix_hasDerivAt _ _ s (hzD s hs)
  · intro s hs
    exact degree_gate_mix_hasDerivAt _ _ s (hyD s hs)
  · exact fun s hs=>(degree_gate_mixed_lift_semigroup (T:=T) A s).trans (hOp s hs)
  · exact hSrc
  · exact hsmall₁
  · exact hsmall₂

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
