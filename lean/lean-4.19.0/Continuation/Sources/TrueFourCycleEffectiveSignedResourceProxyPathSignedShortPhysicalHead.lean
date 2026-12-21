module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectedPhysicalWord
public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortPhysicalWheel
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- The exact fixed rectangular head is priced only on induced short
wheels. Any selected interior or boundary short sectors fit, since the
pointwise positive main bill holds before summing the signed head. -/
theorem effective_proxy_signed_short_physical_head
    {g : Graph} {D U κ : ℝ} (hD : 1≤D) (hU : U∈Icc 0 (degreeGateNormHorizon D))
    (hκ : 1≤κ) (N k : ℕ) (hκL : κ^(2*(k+2)+1:ℕ)≤2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (A : Finset (Fin (k+3))) (B : Finset (Fin (k+2))) :
    let L := k+2
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let F (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
      let ν := effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
      (∑ i∈A,effectiveProxySignedSpokePiece μ ν t t i)+
        (∑ j∈B,effectiveProxySignedFacePiece μ ν t t j)
    let W (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
      ∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,F u w.val
    ∀ c : ℝ,0≤c→effectiveCountOccupiedWheels N k g≤c*D^(k+3) →
    (∑ u : GraphVertex g,effectiveOccupiedAbs
      (fun x y=>D*effectivePhysicalLink g u D x y) (W u))≤
      (2*(2*(L:ℝ)+1)*U^L+8)*c*D*Real.exp (-U) := by
  classical
  intro L μ t F W c _hc hW
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let C := (2*(2*(L:ℝ)+1)*U^L+8)*Real.exp (-U)*(D⁻¹)^L
  have hC : 0≤C := by unfold C;have := hU.1;positivity
  have hF (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) : |F u w|≤C :=
    (effective_proxy_signed_selected_physical_word u hD hU hκ
      (show 0<L by dsimp [L];omega) hκL law hQ w A B).1
  have hMask (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :
      D*effectivePhysicalLink g u D x y∈Icc (0:ℝ) 1 := by
    unfold effectivePhysicalLink
    split
    · rw [mul_inv_cancel₀ hD₀.ne']
      exact ⟨zero_le_one,le_rfl⟩
    · simp
  calc
    _ ≤ ∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,∑ y : effectivePhysicalSpoke g u,
        ∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,|F u w.val| := by
      unfold effectiveOccupiedAbs
      refine sum_le_sum fun u _=>sum_le_sum fun x _=>sum_le_sum fun y _=>?_
      exact ((mul_le_mul_of_nonneg_right (hMask u x y).2 (abs_nonneg (W u x y))).trans_eq
        (one_mul _)).trans (abs_sum_le_sum_abs _ _)
    _ ≤ effectiveCountOccupiedWheels N k g*C :=
      effective_proxy_fixed_short_physical_wheel_fold N k hSort hBound
        (fun u _ _ w=>F u w.val) hC (fun u _ _ w=>hF u w.val)
    _ ≤ (c*D^(k+3))*C := mul_le_mul_of_nonneg_right hW hC
    _ = _ := by
      have hCancel : D^L*(D⁻¹)^L=1 := by rw [←mul_pow,mul_inv_cancel₀ hD₀.ne',one_pow]
      have hPow : D^(k+3)=D^L*D := by
        change D^(k+3)=D^(k+2)*D
        rw [show k+3=k+2+1 by omega,pow_succ]
      rw [hPow]
      unfold C
      calc
        _ = ((2*(2*(L:ℝ)+1)*U^L+8)*c*D*Real.exp (-U))*(D^L*(D⁻¹)^L) := by ring
        _ = _ := by rw [hCancel,mul_one]

#print axioms effective_proxy_signed_short_physical_head
end
end JSP960.TrueFourCycle
