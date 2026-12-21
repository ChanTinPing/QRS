module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldRimEndpoint
public import TrueFourCycleIndependentOffShortActualReleaseRowCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Compose the exact original-word fibre with the actual physical
column and the stopped moment. This layer pays Q(1) using the
literal calibrated native coefficient, not a free weight. -/
theorem off_short_old_actual_decoded_native_stopped_moment (L a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let J := offShortReleaseCutoff L N
    let u := 1+a+b
    let S := degreeGateNormHorizon h
    ∃ D : ℕ,∀ d≥D+J+1,∀ shared : Bool,∀ dial∈Icc (0:ℝ) 1,
    ∀ (A : ℕ→Graph→Finset DegreeGateHostMarkedObject)
      (wheel : Graph→DegreeGateHostMarkedObject→Fin (u+1)→Fin N)
      (pivot : Graph→DegreeGateHostMarkedObject→Fin 3),
    (∀ G,offShortReleaseGood N i G→∀ k∈range J,∀ z∈A k G,
      k+u≤J ∧ z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G ∧
      wheel G z∈offShortAliasFixedLiveWheelBank N u shared ∧
      offShortAliasFixedSeed N u shared (wheel G z)⊆G.toFinset) →
    (∀ G,offShortReleaseGood N i G→∀ q j,
      let T := liveProposals (physicalCompleteOffers N) G
      ∃ (f : CutEdge G) (V₁ V₂ : DegreeGateWord) (x y : ℕ),
      ∀ k∈range J,let F := ((A k G).filter (fun z=>wheel G z=q)).filter (fun z=>pivot G z=j)
      (∀ z∈F,z.1∈G.toFinset) ∧
      (∀ z∈F,∃ P : DegreeGateWord,P.length=k ∧ degreeGateAllowedWord T z.1 none P ∧
        degreeGateWordEnd z.1 P=f.val ∧ z.2.1.1=P++V₁ ∧ z.2.1.2=P++V₂) ∧
      (∀ z : F,∃ t : ℕ,faceVerts z.val.2.2={x,y,t} ∧
        t∈offNativePairFootprint z.val.1 z.val.2.1.1 z.val.2.1.2) ∧
      (∀ z∈F,(offNativePairFootprint z.1 z.2.1.1 z.2.1.2).card≤offShortReleaseOldCap L N)) →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ k∈range J,∑ z∈A k G,|degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N) ≤
      72*Real.exp 2*(offShortReleaseOldCap L N:ℝ)*degreeGateModelQ h 1*
        ((a+b).choose a:ℝ)*S^u*((N:ℝ)*h) := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_short_old_stopped_grouped_native_moment a b,
    off_short_old_actual_all_dial_sector_envelope L,off_fresh_short_deep_gradient_parameters hv hv5,
    eventually_ge_atTop (12:ℕ)] with N hMoment hEnv hNums hN
  intro i hi h J u S
  obtain ⟨D,hD⟩ := hEnv i hi
  refine ⟨D,?_⟩
  intro d hd shared dial hb A wheel pivot hGeom hDecode
  let ζ := offShortReleaseStripe N i
  let M := offShortReleaseOldCap L N
  let Q := 4*degreeGateModelQ h 1
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨hX,hSX,hh,hInv,_,_,hJet⟩ := hNums i hi'
  rw [hEq] at hh hInv hSX
  have hh' : 0<h := by linarith
  have hζ : 0≤ζ := (div_nonneg (by norm_num) hh'.le).trans hInv
  have hζS : ζ*S≤1 := by
    let X := (N:ℝ)^offShortReleaseV
    change 1 ≤ X at hX
    change S ≤ X at hSX
    change 3200*X^2*(1000*X^3*ζ) ≤ 1 at hJet
    have hX4 : X≤X^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤5 by decide)
    have hw := mul_le_mul_of_nonneg_right hX4 hζ
    have hs := mul_le_mul_of_nonneg_left hSX hζ
    nlinarith only [hJet,hw,hs]
  have hS : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
  have hF := hMoment i hi shared d J dial (M:ℝ) Q (by positivity) hQ A wheel pivot
  refine (hF (fun G hg k hk z hz=>(hGeom G hg k hk z hz).2.2)
    (fun G hg k hk z hz=>?_) (fun G hg q j=>?_)).trans_eq (by unfold Q M; ring)
  · obtain ⟨hK,hZ,_,_⟩ := hGeom G hg k hk z hz
    exact hD d hd G hg dial hb a b k (by unfold u at hK; omega) z hZ
  · let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    obtain ⟨f,V₁,V₂,x,y,hRead⟩ := hDecode G hg q j
    refine ⟨f,?_,?_⟩
    · intro k hk
      obtain ⟨hRoot,hWords,hOld,hCap⟩ := hRead k hk
      exact off_short_old_decoded_same_wheel_actual_column hw k M h hh' f V₁ V₂ x y _
        hRoot hWords hOld hCap
    · have hEntry (e g : CutEdge G) : 0≤offShortTrueIncidenceMatrix G T hw h e g := by
        unfold offShortTrueIncidenceMatrix
        apply mul_nonneg (inv_nonneg.mpr hh'.le)
        exact Finset.sum_nonneg (fun τ _=>by split <;> norm_num)
      have hNonneg : ∀ k e,0≤((offShortTrueIncidenceMatrix G T hw h)^k) e f := by
        intro k
        induction k with
        | zero => intro e; rw [pow_zero,Matrix.one_apply]; split <;> norm_num
        | succ k ih =>
          intro e
          rw [pow_succ',Matrix.mul_apply]
          exact Finset.sum_nonneg (fun j _=>mul_nonneg (hEntry e j) (ih j))
      exact off_short_true_port_signed_mass_cap_unsigned G T hw h ζ a b J f
        hh hζ hζS hS (off_short_release_actual_trunk_row hN i G hg) hNonneg

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
