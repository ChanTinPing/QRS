module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSignedFamily
public import BookPrivateCavitySameMStaticTrueDegreeGateHostLateFirstCorrelation
public import BookPrivateCavitySameMStaticTrueDegreeGateHostThirdProfile
@[expose] public section

namespace JSP960.BookPrivateCavity
open Real Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem degree_gate_physical_site_profiles_from_box (N r : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hTriple : ¬degreeGateTripleLarge N r g)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (h S X P K ζ : ℝ) (hh : 1≤h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hX : 1≤X) (hSX : S≤X) (hζ : 1/√h≤ζ) (hζ1 : ζ≤1)
    (hSmall : X*S*(4*(2200*X^3*ζ)+6/h+192*S/h)≤1/2)
    (hMh : 300*X^3≤h) (hP : 10000*X^4≤P) (hPx : (r+4:ℕ)≤2*√h)
    (hK : 6≤K) (hKr : 16*(1+(r+4:ℕ))≤K^2) (hKP : 60000*P^6≤K)
    (hKQ : nativeThirdJetQ P≤K) (hKC : nativeThirdJetC P≤K)
    (_hKF2 : nativeThirdJetF2 P≤K) (hKZ : 2212*P^4≤K) (hKD : 2200*X^3≤K) (hKX : 8*X≤K) :
    let C := physicalCatalog g T hw
    let A := degreeGatePhysicalC g T hw h
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (M τ) h S
    (∀ s∈Set.Icc 0 S,‖exp ℝ ((-s) • A)‖≤X) →
    (∀ i,|((C.offers i).card:ℝ)/h-1|≤ζ ∧ ((C.offers i).card:ℝ)≤2*h) →
    (∀ i : CutEdge g,|degreeGateIncDegree T i.1/h-1|≤ζ) →
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→
      |(Y τ s e q).v 0|≤8*X/h ∧ (Y τ s e q).v 0≤1/2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v 0)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v 0)-1|≤2200*X^3*ζ ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v 0)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v 0)-1|≤2200*X^3*ζ) →
    DegreeGateLateSiteBox g T hw (fun τ=>Z τ S) (fun τ=>Y τ S) h S K ζ := by
  intro C A Z Y hOp hRow hInc hBase
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hx0 : 0<√h := Real.sqrt_pos.mpr hh0
  have hx : 1≤√h := (Real.le_sqrt (by norm_num) hh0.le).mpr (by simpa using hh)
  have hz : 0≤ζ := (one_div_pos.mpr hx0).le.trans hζ
  have hxP : X≤P := by
    have h : X≤X^4 := by simpa using (pow_le_pow_right₀ hX (show (1:ℕ)≤4 by decide))
    nlinarith only [h,hP,pow_nonneg (zero_le_one.trans hX) 4]
  have hp : 1≤P := hX.trans hxP
  have hpK : P≤K := by
    have h : P≤P^6 := by simpa using (pow_le_pow_right₀ hp (show (1:ℕ)≤6 by decide))
    nlinarith only [h,hKP,pow_nonneg (zero_le_one.trans hp) 6]
  have hk0 : 0≤K := by linarith
  have hk1 : 1≤K := by linarith
  have hhζ : 1/h≤ζ := by
    have hhS : √h≤h := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hh0.le,by nlinarith only [hh,sq_nonneg (h-1)]⟩
    exact (div_le_div_of_nonneg_left (by norm_num) hx0 hhS).trans hζ
  have hRow' (e : CutEdge g) : ((C.offers e).card:ℝ)/h≤2 := (div_le_iff₀ hh0).mpr (hRow e).2
  have hs : S∈Set.Icc 0 S := ⟨hS,le_rfl⟩
  have hA0 : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,by norm_num⟩
  have hD0 : 0≤2200*X^3*ζ := by have := zero_le_one.trans hX; positivity
  have hOrd := degree_gate_physical_second_profiles g T hw M hM 0 h S X (2200*X^3*ζ) P hA0 hh hS hCut
    hX hSX hD0 hMh hSmall hP hOp hRow'
    (fun s hs τ e q hq=>(hBase s hs τ e q hq).2.1)
    (fun s hs τ e q hq=>⟨(hBase s hs τ e q hq).2.2.1,(hBase s hs τ e q hq).2.2.2.1,
      (hBase s hs τ e q hq).2.2.2.2.1⟩)
  have hClose := degree_gate_physical_zero_first_profile g T hw M hM h S X P ζ hh hS hCut hX hSX hxP hhζ
    hOp (fun e=>⟨hRow' e,(hRow e).1⟩) (fun s hs τ e=>(hOrd.1 s hs τ e).1)
    (fun s hs τ i q hq=>⟨(hOrd.2.1 s hs τ i q hq).1,(hBase s hs τ i q hq).1,(hBase s hs τ i q hq).2.1⟩)
    (fun s hs τ i q hq=>⟨(hBase s hs τ i q hq).2.2.2.1,(hBase s hs τ i q hq).2.2.2.2.1,
      (hBase s hs τ i q hq).2.2.2.2.2⟩)
  have hCorr := degree_gate_physical_late_first_correlation N r g T hw hG hTriple (√h) ζ P K S hx hζ hζ1 hPx hp hK hKr hKP
    hS (hSX.trans hxP) (fun τ i=>(Z τ S i).d 0)
  rw [sq_sqrt hh0.le] at hCorr
  have hCorr' := hCorr (fun t ht=>(hOp t ht).trans hxP) (fun i=>⟨hInc i,(hRow i).2⟩) hClose.1
    (fun e=>(hOrd.2.2.1 S hs e).1)
  refine ⟨?_,?_,?_,?_,hCorr'.1,hCorr'.2⟩
  · intro τ i
    exact ((hOrd.1 S hs τ i).1).trans (div_le_div_of_nonneg_right hpK hh0.le)
  · intro i
    exact ⟨((hOrd.2.2.1 S hs i).1).trans (mul_le_mul_of_nonneg_right hpK hh0.le),
      ((hOrd.2.2.1 S hs i).2).trans hKC⟩
  · intro i q hq
    have hMixed := hOrd.2.2.2 S hs i q hq
    refine ⟨hMixed.1.trans hpK,hMixed.2.trans (div_le_div_of_nonneg_right hKC hh0.le),?_⟩
    intro τ
    have hB := hBase S hs τ i q hq
    have hOrd' := hOrd.2.1 S hs τ i q hq
    have hY0 : 8*X/h≤K*ζ := by
      calc
        _≤K/h := div_le_div_of_nonneg_right hKX hh0.le
        _=K*(1/h) := div_eq_mul_one_div K h
        _≤_ := mul_le_mul_of_nonneg_left hhζ hk0
    refine ⟨hB.1.trans hY0,hB.2.1,hOrd'.1.trans (div_le_div_of_nonneg_right hpK hh0.le),?_,?_⟩
    · refine hOrd'.2.trans ((div_le_div_of_nonneg_right hKQ (sq_nonneg h)).trans ?_)
      exact div_le_div_of_nonneg_left hk0 hh0 (by nlinarith only [hh,sq_nonneg (h-1)])
    · have H := hClose.2 S hs τ i q hq
      have h2 : 2212*P^4≤K*K := hKZ.trans (le_mul_of_one_le_right hk0 hk1)
      let k : ℝ := if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0
      change |(Y τ S i q).d 0+S/h*k|≤K/h*(K*ζ)
      have hAlg : S/h*k=S*k/h := by ring
      rw [hAlg]
      refine H.trans ?_
      calc
        _≤(K*K*ζ)/h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hz) hh0.le
        _=_ := by ring
  · intro e q hq τ
    have H := hBase S hs τ e q hq
    exact ⟨H.2.2.1,H.2.2.2.1.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKD hz)⟩

end
end JSP960.BookPrivateCavity
