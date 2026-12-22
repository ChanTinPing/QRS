module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedGramNumerical
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRestrictedNumerical
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalRestricted
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelSubstitution
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

set_option maxHeartbeats 850000 in
theorem degree_gate_actual_first_jet_correlation_rates (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (f : CutFace T→CutEdge g→ℝ) (x P ζ s : ℝ)
    (hx : 1≤x) (hP : 2≤P) (hζ : 1/x≤ζ) (hζ' : ζ≤1) (hs : 0≤s) (hsP : s≤P) :
    let h := x^2
    let C := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean C
    let b := fun i : CutEdge g=>EuclideanSpace.single i (1:ℝ)
    let G := degreeGateSignedGram univ (degreeGatePhysicalWeight g T)
    let X := fun τ i=>degreeGateSignedFirstKernel C h s (fun j=>degreeGateIncWeight τ.1 j.1) i
    (∀ t∈Icc 0 s,‖exp ((-t) • C)‖≤P)→
    (∀ i,‖A (b i)‖≤2/x ∧ ‖A (A (b i))‖≤P/h)→
    (∀ i : CutEdge g, |degreeGateIncDegree T i.1/h-1|≤ζ ∧ ((physicalCatalog g T hw).offers i).card≤2*h)→
    (∀ i j : CutEdge g, |h*⟪A (b i),A (b j)⟫-(if i=j then 2 else 0)|≤2*ζ)→
    ‖G‖≤P*h→(∀ τ i,|f τ i-X τ i|≤P*ζ/h)→
    (∀ i,∑ τ,|f τ i|≤P*h)→(∀ i,∑ τ,|X τ i|≤P*h)→
    (∀ i j : CutEdge g, |(∑ τ,f τ i*f τ j)-(if i=j then 2*s^2 else 0)|≤100*P^9*ζ) ∧
    (∀ i j : CutEdge g,(i=j ∨ (i≠j ∧ ∃ q : CutFace T,i.1∈q.1.edges ∧ j.1∈q.1.edges))→
      |(∑ τ,f τ i*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)|≤42*P^5*ζ) := by
  intro h C A b G X hOp hCol hRow hQuad hG hClose hF hX
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0≤P := by linarith
  have hxp : 0<x := by linarith
  have hh : 0<h := by dsimp [h]; positivity
  have hζ₀ : 0≤ζ := (by positivity : 0≤1/x).trans hζ
  let m := 2/x
  let n := P/h
  let J := s*(P*s*n+P*((2/h)*(s+1)))
  let E₁ := s*(m*(P*s^2*n)+((2/h)*(s+1))*(P*s*m))
  let E₂ := s*(P*s*m*n+((2/h)*(s+1))*P*m)
  have hSmall := degree_gate_signed_kernel_scale P x hP₁ hx s P hs hsP hP₀ le_rfl
  have hSub := degree_gate_physical_signed_kernel_substitution g T hw f X (P*ζ/h) (P*h) (P*h) (2*h)
    (by positivity) hClose hF hX (fun i=>(hRow i).2)
  have hPow (n : ℕ) (hn : n≤9) : P^n≤P^9 := by
    have heq : n+(9-n)=9 := by omega
    rw [←heq,pow_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP₁)
  have hPow2 : P^2*ζ≤P^9*ζ := mul_le_mul_of_nonneg_right (hPow 2 (by decide)) hζ₀
  constructor
  · intro i j
    let M := fun v w : CutEdge g=>∑ τ,X τ v*X τ w
    let a := degreeGateWalk2 g.toFinset T i.1 j.1/h
    let δ := (if i=j then (2:ℝ) else 0)
    have hK := degree_gate_physical_kernel_covariance_error g T hw h s P m n ζ hh hs hP₀
      (by dsimp [m]; positivity) (by dsimp [n]; positivity) hζ₀ hOp hCol (fun e=>(hRow e).1) i j
    have hN := degree_gate_signed_covariance_scale P x ζ s J ‖G‖ hP₁ hx hζ₀ hs hsP
      (by dsimp [J,n]; positivity) hSmall.1 (norm_nonneg _) hG
    have hKA : |M i j-s^2*a|≤47*P^9*(ζ+1/x) := hK.trans hN
    have hA : |a-δ|≤2*ζ := by
      change |degreeGateWalk2 g.toFinset T i.1 j.1/h-δ|≤2*ζ
      rw [←degree_gate_physical_quadratic_covariance g T hw h hh i j]
      exact hQuad i j
    have hQ : |s^2*a-s^2*δ|≤2*P^2*ζ := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg s)]
      exact (mul_le_mul (pow_le_pow_left₀ hs hsP 2) hA (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    have hD : |(∑ τ,f τ i*f τ j)-M i j|≤2*P^2*ζ :=
      (hSub.1 i j).trans_eq (by field_simp [hh.ne']; ring)
    have hEq : (∑ τ,f τ i*f τ j)-(if i=j then 2*s^2 else 0)=
        ((∑ τ,f τ i*f τ j)-M i j)+(M i j-s^2*a)+(s^2*a-s^2*δ) := by
      dsimp [δ]; split_ifs <;> ring
    rw [hEq]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hD hKA)) hQ)).trans ?_
    have hXζ := mul_le_mul_of_nonneg_left hζ (show 0≤47*P^9 by positivity)
    nlinarith only [hPow2,hXζ,show 0≤P^9*ζ by positivity]
  · intro i j hRel
    have hK := degree_gate_physical_kernel_restricted_profile g T hw h s P m n ζ (2*ζ) hh hs
      hP₀ (by dsimp [m]; positivity) (by dsimp [n]; positivity) hζ₀ hOp hCol (fun e=>(hRow e).1) i j hRel (hQuad i j)
    have hN := degree_gate_signed_restricted_scale P x ζ (2*ζ) s E₁ E₂ hP₁ hx hζ₀ hζ'
      (by positivity) le_rfl hs hsP hSmall.2.1 hSmall.2.2
    have hQ := hK.trans hN
    have hD := (hSub.2 i j).trans_eq (show P*ζ/h*(2*h)=2*P*ζ by field_simp [hh.ne'])
    rw [show (∑ τ,f τ i*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)=
        ((∑ τ,f τ i*degreeGateIncWeight τ.1 j.1)-(∑ τ,X τ i*degreeGateIncWeight τ.1 j.1))+
        ((∑ τ,X τ i*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)) by ring]
    refine ((abs_add_le _ _).trans (add_le_add hD hQ)).trans ?_
    have hA : P≤P^5 := by
      rw [show P^5=P*P^4 by ring]
      exact le_mul_of_one_le_right hP₀ (one_le_pow₀ hP₁)
    have hE := mul_le_mul_of_nonneg_right hA hζ₀
    have hXζ := mul_le_mul_of_nonneg_left hζ (show 0≤20*P^5 by positivity)
    nlinarith only [hE,hXζ]

end
end JSP960.BookPrivateCavity
