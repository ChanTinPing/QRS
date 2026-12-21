module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLateCorrelationGeometry
public import BookPrivateCavitySameMStaticTrueDegreeGateHostKernelRows
public import BookPrivateCavitySameMStaticTrueDegreeGateHostZeroFirstProfile
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_late_first_correlation (N r : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hTriple : ¬degreeGateTripleLarge N r g) (x ζ P K s : ℝ)
    (hx : 1≤x) (hζ : 1/x≤ζ) (hζ1 : ζ≤1) (hPx : (r+4:ℕ)≤2*x)
    (hP : 1≤P) (hK : 6≤K) (hKr : 16*(1+(r+4:ℕ))≤K^2)
    (hKP : 60000*P^6≤K) (hs : 0≤s) (hsP : s≤P)
    (f : CutFace T→CutEdge g→ℝ) :
    let h := x^2
    let C := degreeGatePhysicalC g T hw h
    let J := fun τ i=>degreeGateSignedFirstKernel C h s (fun e=>degreeGateIncWeight τ.1 e.1) i
    (∀ u∈Set.Icc 0 s,‖exp ℝ ((-u) • C)‖≤P) →
    (∀ i : CutEdge g, |degreeGateIncDegree T i.1/h-1|≤ζ ∧ ((physicalCatalog g T hw).offers i).card≤2*h) →
    (∀ τ i,|f τ i-J τ i|≤60000*P^6*ζ/h) →
    (∀ i,∑ τ,|f τ i|≤P*h) →
    (∀ i j : CutEdge g, |(∑ τ,f τ i*f τ j)-(if i=j then 2*s^2 else 0)|≤100*K^9*ζ) ∧
    (∀ i j : CutEdge g,(i=j ∨ (i≠j ∧ ∃ q : CutFace T,i.1∈q.1.edges ∧ j.1∈q.1.edges))→
      |(∑ τ,f τ i*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)|≤42*K^5*ζ) := by
  intro h C J hOp hRow hClose hMix
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hζ0 : 0≤ζ := (one_div_pos.mpr hx0).le.trans hζ
  have hh : 1≤h := by dsimp [h]; nlinarith [sq_nonneg (x-1)]
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hP0 : 0≤P := zero_le_one.trans hP
  have hPk : P≤K := by
    have H : P≤P^6 := by simpa using (pow_le_pow_right₀ hP (show (1:ℕ)≤6 by decide))
    nlinarith only [H,hKP,pow_nonneg hP0 6]
  have hGeo := degree_gate_physical_late_correlation_geometry N r g T hw hG hTriple x ζ K hx hζ hζ1 hPx hK hKr hRow
  have hDegree (i : CutEdge g) : degreeGateIncDegree T i.1≤2*h := by
    apply (div_le_iff₀ hh0).mp
    linarith only [(abs_le.mp (hRow i).1).2,hζ1]
  have hJ := degree_gate_physical_first_kernel_rows g T hw h s P hh hs hP hsP hOp hDegree
    (fun i=>(hRow i).2)
  have hp3 : 16*P^3≤K := by
    have H : P^3≤P^6 := pow_le_pow_right₀ hP (by decide)
    nlinarith only [H,hKP,pow_nonneg hP0 6]
  exact degree_gate_actual_first_jet_correlation_rates g T hw f x K ζ s hx (by linarith)
    hζ hζ1 hs (hsP.trans hPk) (fun u hu=>(hOp u hu).trans hPk) hGeo.1 hRow hGeo.2.1 hGeo.2.2
    (fun τ i=>(hClose τ i).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKP hζ0) hh0.le))
    (fun i=>(hMix i).trans (mul_le_mul_of_nonneg_right hPk hh0.le))
    (fun i=>(hJ i).trans (mul_le_mul_of_nonneg_right hp3 hh0.le))

end
end JSP960.BookPrivateCavity
