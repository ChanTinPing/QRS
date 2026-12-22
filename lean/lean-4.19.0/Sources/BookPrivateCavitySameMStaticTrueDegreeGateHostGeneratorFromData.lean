module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSiteProfiles
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualMovingData
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRootSignedEnvelope
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRawEndpoint
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRawEarlyRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_moving_second_profile_of_data (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (h X P ζ : ℝ) (d : DegreeGateActualMovingData g T hw M h X ζ)
    (hh : 1≤h) (hX : 1≤X) (hs : degreeGateNormHorizon h≤X) (hζ : 0≤ζ)
    (hSmall : X*degreeGateNormHorizon h*(4*(2200*X^3*ζ)+6/h+192*degreeGateNormHorizon h/h)≤1/2)
    (hMh : 300*X^3≤h) (hP : 10000*X^4≤P) (s : ℝ) (hS : s∈Set.Ico 0 (degreeGateNormHorizon h))
    (a : ℝ) (ha : a∈Set.Icc 0 1) :
    let C := physicalCatalog g T hw
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h s s
    (∀ τ e, |(Z τ e).d a|≤P/h ∧ |(Z τ e).dd a|≤nativeThirdJetQ P/h^2) ∧
    (∀ e,(∑ τ,|(Z τ e).d a|)≤P*h ∧ (∑ τ,|(Z τ e).dd a|)≤nativeThirdJetC P) := by
  intro C Z
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hx0 : 0≤X := zero_le_one.trans hX
  let D := 2200*X^3*ζ
  have hD : 0≤D := by dsimp [D]; positivity
  have hSm : X*s*(4*D+6/h+192*s/h)≤1/2 := by
    refine le_trans ?_ hSmall
    refine mul_le_mul (mul_le_mul_of_nonneg_left hS.2.le hx0) ?_ (by have := hS.1; positivity)
      (mul_nonneg hx0 (hS.1.trans hS.2.le))
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS.2.le (by norm_num)) hh0.le) _
  have hQ := degree_gate_physical_second_profiles g T hw M d.lim a h s X D P ha hh hS.1 hS.2
    hX (hS.2.le.trans hs) hD hMh hSm hP
    (fun u hu=>d.semi u ⟨hu.1,hu.2.trans hS.2.le⟩) (fun e=>(div_le_iff₀ hh0).mpr (d.rows e).2)
    (fun u hu τ e q hq=>((d.base s hS u hu a ha τ).2 e q hq).2.1)
    (fun u hu τ e q hq=>by
      have H := (d.base s hS u hu a ha τ).2 e q hq
      exact ⟨H.2.2.1,H.2.2.2.1,H.2.2.2.2.1⟩)
  exact ⟨hQ.1 s ⟨hS.1,le_rfl⟩,hQ.2.2.1 s ⟨hS.1,le_rfl⟩⟩

set_option maxHeartbeats 1100000 in
theorem degree_gate_moving_late_endpoint_of_data (N r : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N) (hTriple : ¬degreeGateTripleLarge N r g)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (h X P K ζ : ℝ) (d : DegreeGateActualMovingData g T hw M h X ζ)
    (hh : 1≤h) (hX : 1≤X) (hs : degreeGateNormHorizon h≤X) (hζ : 1/√h≤ζ) (hζ1 : ζ≤1)
    (hSmall : X*degreeGateNormHorizon h*(4*(2200*X^3*ζ)+6/h+192*degreeGateNormHorizon h/h)≤1/2)
    (hMh : 300*X^3≤h) (hP : 10000*X^4≤P) (hPx : (r+4:ℕ)≤2*√h)
    (hK : 6≤K) (hKr : 16*(1+(r+4:ℕ))≤K^2) (hKP : 60000*P^6≤K)
    (hKQ : nativeThirdJetQ P≤K) (hKC : nativeThirdJetC P≤K)
    (hKF2 : nativeThirdJetF2 P≤K) (hKZ : 2212*P^4≤K) (hKD : 2200*X^3≤K) (hKX : 8*X≤K) :
    let C := physicalCatalog g T hw
    let H := degreeGateNormHorizon h
    ∀ e : CutEdge g,∀ a∈Set.Icc (0:ℝ) 1,
      |∑ τ,(C.degreeGateNativeTapeJet τ (M τ) e (degreeGateTime h H)).dd a|≤
        Real.exp (-H)*(Real.exp 1*(3300*K^11*ζ)) := by
  intro C H e a ha
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hx0 : 0≤X := zero_le_one.trans hX
  have hζ0 : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg _)).trans hζ
  have hK1 : 1≤K := by linarith
  have hXK : X≤K := by linarith
  have hHK := hs.trans hXK
  have hhζ : 1/h≤ζ := by
    have hhS : √h≤h := (Real.sqrt_le_iff).mpr ⟨hh0.le,by nlinarith only [hh,sq_nonneg (h-1)]⟩
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hh0) hhS).trans hζ
  have hRow' (i : CutEdge g) : |degreeGateIncDegree T i.1/h-1|≤ζ := by
    have hEq : degreeGateIncDegree T i.1=((C.offers i).card:ℝ) := by
      rw [degree_gate_physical_offers_card_exact g T hw i]
      rfl
    rw [hEq]
    exact (d.rows i).1
  have hSm (s : ℝ) (hS : s∈Set.Ico 0 H) : X*s*(4*(2200*X^3*ζ)+6/h+192*s/h)≤1/2 := by
    refine le_trans ?_ hSmall
    refine mul_le_mul (mul_le_mul_of_nonneg_left hS.2.le hx0) ?_ (by have := hS.1; positivity)
      (mul_nonneg hx0 (hS.1.trans hS.2.le))
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS.2.le (by norm_num)) hh0.le) _
  have hBox (s : ℝ) (hS : s∈Set.Ico 0 H) :
      DegreeGateLateSiteBox g T hw (fun τ=>C.degreeGateParameterClampedLog (M τ) h s s)
        (fun τ=>degreeGateParameterClampedHit (M τ) h s s) h s K ζ :=
    degree_gate_physical_site_profiles_from_box N r g T hw hG hTriple M d.lim h s X P K ζ hh hS.1 hS.2 hX
      (hS.2.le.trans hs) hζ hζ1 (hSm s hS) hMh hP hPx hK hKr hKP hKQ hKC hKF2 hKZ hKD hKX
      (fun u hu=>d.semi u ⟨hu.1,hu.2.trans hS.2.le⟩) d.rows hRow'
      (fun u hu τ i q hq => (d.base s hS u hu 0 ⟨le_rfl,by norm_num⟩ τ).2 i q hq)
  have hZero := degree_gate_physical_zero_signed_family g T hw M d.lim h K ζ hh hK1 hhζ
    hHK (fun s hs=>(d.semi s hs).trans hXK) d.rows hBox
  have hCount : (∑ τ : CutFace T, if τ∈C.offers e then (1:ℝ) else 0)≤2*h := by
    have hSet : (univ.filter (fun τ : CutFace T=>τ∈C.offers e))=C.offers e := by ext τ; simp
    rw [←sum_filter,hSet,sum_const,nsmul_eq_mul,mul_one]
    exact (d.rows e).2
  have hD0 : 0≤2200*X^3*ζ := by positivity
  have hp : 1≤P := by
    have h4 : 1≤X^4 := one_le_pow₀ hX
    linarith only [h4,hP]
  have hpK : P≤K := by
    have h6 : P≤P^6 := by simpa using (pow_le_pow_right₀ hp (show (1:ℕ)≤6 by decide))
    nlinarith only [h6,hKP,pow_nonneg (zero_le_one.trans hp) 6]
  have hFull (s : ℝ) (hS : s∈Set.Ioo 0 H) (b : ℝ) (hb : b∈Set.Icc 0 1) := by
    let hS' : s∈Set.Ico 0 H := ⟨hS.1.le,hS.2⟩
    exact degree_gate_physical_third_profiles g T hw M d.lim b h s X (2200*X^3*ζ) P hb hh hS.1.le hS.2
      hX (hS.2.le.trans hs) hD0 hMh (hSm s hS') hP (fun u hu=>d.semi u ⟨hu.1,hu.2.trans hS.2.le⟩)
      (fun e=>(div_le_iff₀ hh0).mpr (d.rows e).2)
      (fun u hu τ i q hq=>((d.base s hS' u hu b hb τ).2 i q hq).2.1)
      (fun u hu τ i q hq=>by
        have H := (d.base s hS' u hu b hb τ).2 i q hq
        exact ⟨H.2.2.1,H.2.2.2.1,H.2.2.2.2.1⟩)
  apply degree_gate_native_root_signed_envelope C M d.lim e h K ζ hh0 hK1 hhζ hCount
    (fun s hs b hb τ=>(d.base s ⟨hs.1.le,hs.2⟩ s ⟨hs.1.le,le_rfl⟩ b hb τ).1 e)
    (fun s hs=>hZero s hs e) ?_ ?_ a ha
  · intro s hs b hb τ
    have H := (hFull s hs b hb).1 s ⟨hs.1.le,le_rfl⟩ τ e
    exact ⟨H.1.trans (div_le_div_of_nonneg_right hpK hh0.le),
      H.2.1.trans (div_le_div_of_nonneg_right hKQ (sq_nonneg h))⟩
  · intro s hs b hb
    have H := (hFull s hs b hb).2.2.1 s ⟨hs.1.le,le_rfl⟩ e
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_right hpK hh0.le),H.2.1.trans hKC,
      H.2.2.trans (div_le_div_of_nonneg_right hKF2 hh0.le)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
