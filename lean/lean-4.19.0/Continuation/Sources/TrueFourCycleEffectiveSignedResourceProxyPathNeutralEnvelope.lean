module

public import TrueFourCycleEffectiveSignedResourceProxyGlobalInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical
noncomputable section

/-- The neutral (neutral time-zero third root) budget does not require
a signed comparison of its full roster. The literal omitted/marginal
ratio is bounded by four using the same private field as the proxy. -/
theorem effective_proxy_physical_neutral_from_row_mass
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (hit : CutEdge g→CutFace T→ℝ→ℝ)
    {D u B : ℝ} (hD : 0<D)
    (C : ℝ→CutEdge g→CutFace T→ℝ)
    (hBand : let Γ := physicalCatalog g T hw
      let t := effectiveLinkPhysicalTime D u
      ∀ e q,0≤Γ.omit hit e q t ∧ Γ.omit hit e q t≤2*Real.exp (-u))
    (hSurvive : let Γ := physicalCatalog g T hw
      let t := effectiveLinkPhysicalTime D u
      ∀ e,Real.exp (-u)/2≤Γ.survive hit e t)
    (hMass : let Γ := physicalCatalog g T hw
      let t := effectiveLinkPhysicalTime D u
      (∑ e,∑ q∈Γ.offers e,|C t e q|)≤B*D) :
    let Γ := physicalCatalog g T hw
    let t := effectiveLinkPhysicalTime D u
    (∑ e,∑ q∈Γ.offers e,|(Real.exp (2*u)/D)*
      ((Γ.omit hit e q t*C t e q)/Γ.survive hit e t)|)≤(4*B)*Real.exp (2*u) := by
  intro Γ t
  have hS (e : CutEdge g) : 0<Γ.survive hit e t :=
    (by positivity : 0<Real.exp (-u)/2).trans_le (hSurvive e)
  have H (e : CutEdge g) (q : CutFace T) :
      Γ.omit hit e q t/(Γ.survive hit e t)≤4 := by
    apply (div_le_iff₀ (hS e)).2
    linarith only [(hBand e q).2,hSurvive e]
  have hA (e : CutEdge g) (q : CutFace T) :
      |(Real.exp (2*u)/D)*((Γ.omit hit e q t*C t e q)/Γ.survive hit e t)|
      ≤ ((Real.exp (2*u)/D)*4)*|C t e q| := by
    calc
      _ = (Real.exp (2*u)/D)*(Γ.omit hit e q t/(Γ.survive hit e t))*|C t e q| := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp (2*u)/D),abs_div,abs_mul,
          abs_of_nonneg (hBand e q).1,abs_of_pos (hS e)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (H e q) (by positivity)) (abs_nonneg _)
  calc
    _ ≤ ∑ e,∑ q∈Γ.offers e,((Real.exp (2*u)/D)*4)*|C t e q| :=
      sum_le_sum fun e _=>sum_le_sum fun q _=>hA e q
    _ = ((Real.exp (2*u)/D)*4)*(∑ e,∑ q∈Γ.offers e,|C t e q|) := by simp_rw [mul_sum]
    _ ≤ ((Real.exp (2*u)/D)*4)*(B*D) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by field_simp [hD.ne'];ring

#print axioms effective_proxy_physical_neutral_from_row_mass
end
end JSP960.TrueFourCycle
