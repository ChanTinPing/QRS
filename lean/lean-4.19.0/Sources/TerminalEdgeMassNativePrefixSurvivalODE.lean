module

public import TerminalEdgeMassNativePrefixFaceCollapse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateFaceDenom (Y : Edge→Offer→ℝ) (q : Offer) :=
  ∏ e∈q.edges.toFinset,(1-Y e q)

def degreeGateAmbientFaceLog (Z : Edge→ℝ) (q : Offer) :=
  ∑ e∈q.edges.toFinset,Z e

theorem degree_gate_aggregate_survival_derivative (R : Finset Edge) (T : Finset Offer)
    (hT : ∀ q∈T,q.edges.toFinset⊆R) (a h s : ℝ) (τ : Offer)
    (Z : ℝ→Edge→ℝ) (Y : Edge→Offer→ℝ)
    (hZ : ∀ e∈R,HasDerivAt (fun x=>Z x e)
      (1-(∑ q∈T.filter (fun q=>e∈q.edges),degreeGateAttenuation a e q τ*
        Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e)/degreeGateFaceDenom Y q)/h) s) :
    HasDerivAt (fun x=>∑ e∈R,Real.exp (-x+Z x e))
      (-(Real.exp (-s)/h)*
        ∑ q∈T,(3-2*a*(if degreeGateDistinctOverlap q τ then 1 else 0))*
          (Real.exp (degreeGateAmbientFaceLog (Z s) q)/degreeGateFaceDenom Y q)) s := by
  have hEach (e : Edge) (he : e∈R) :=
    (((hasDerivAt_id s).neg).add (hZ e he)).exp
  have hRaw := HasDerivAt.fun_sum (u:=R) hEach
  apply hRaw.congr_deriv
  let F (q : Offer) := Real.exp (degreeGateAmbientFaceLog (Z s) q)/degreeGateFaceDenom Y q
  change (∑ e∈R,Real.exp (-s+Z s e)*(-1+(1-(∑ q∈T.filter (fun q=>e∈q.edges),
    degreeGateAttenuation a e q τ * Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e)/
      degreeGateFaceDenom Y q)/h))) = _
  have hEq (e : Edge) :
      Real.exp (-s+Z s e)*(-1+(1-(∑ q∈T.filter (fun q=>e∈q.edges),
        degreeGateAttenuation a e q τ * Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e)/
          degreeGateFaceDenom Y q)/h)) =
      -(Real.exp (-s)/h)*(∑ q∈T.filter (fun q=>e∈q.edges),degreeGateAttenuation a e q τ*F q) := by
    rw [show (-1+(1-(∑ q∈T.filter (fun q=>e∈q.edges),
        degreeGateAttenuation a e q τ * Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e)/
          degreeGateFaceDenom Y q)/h)) = -(1/h)*(∑ q∈T.filter (fun q=>e∈q.edges),
        degreeGateAttenuation a e q τ * Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e)/
          degreeGateFaceDenom Y q) by ring,←mul_assoc,mul_sum,mul_sum]
    apply sum_congr rfl
    intro q _
    have hE : Real.exp (-s+Z s e)*Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e)=
        Real.exp (-s)*Real.exp (degreeGateAmbientFaceLog (Z s) q) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    dsimp [F]
    calc
      _ = -((Real.exp (-s+Z s e)*Real.exp (degreeGateAmbientFaceLog (Z s) q-Z s e))/h)*
          (degreeGateAttenuation a e q τ/(degreeGateFaceDenom Y q)) := by ring
      _ = _ := by rw [hE]; ring
  simp_rw [hEq]
  rw [←mul_sum,degree_gate_scalar_survival_face_collapse R T hT a τ F]

#print axioms degree_gate_aggregate_survival_derivative

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
