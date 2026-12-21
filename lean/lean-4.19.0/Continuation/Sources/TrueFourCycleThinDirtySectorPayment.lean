module

public import TrueFourCycleThinActualSectorAtlas
public import TrueFourCycleThinDisjointOwnerCoverage
public import TrueFourCycleThinMinimalDisjointCoverage
public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointHarmonic
public import TrueFourCycleIndependentOffNativeNestedActualHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

private abbrev offThinRepeatedOwnerSelect (shared equal : Bool) (N d : ℕ) (G : Graph)
    (base : Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  offThinRepeatedSelect shared equal N d G base z ∧
    offThinRepeatedMin shared≤degreeGateNativePositiveCount N d G z ∧
    degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10

private abbrev offThinMinimalOwnerSelect (extra equal : Bool) (N d : ℕ) (G : Graph)
    (base : Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  offThinMinimalDisjointSelect extra equal N d G base z ∧
    1≤degreeGateNativePositiveCount N d G z ∧
    degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10

private theorem off_thin_dirty_original_count_pos (N d : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d z.2.1.1.length
      z.2.1.2.length (longInjectiveCommonCount z) G) :
    1≤degreeGateNativePositiveCount N d G z := by
  have hCount := off_thin_native_cell_positive_count _ _ _ _ _ _ _ hz
  have hBounds := longInjective_common_count_spec z.2.1.1 z.2.1.2
  have hKL := hBounds.1
  have hKR := hBounds.2.1
  change longInjectiveCommonCount z≤z.2.1.1.length at hKL
  change longInjectiveCommonCount z≤z.2.1.2.length at hKR
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hmn,hObj⟩ := mem_image.mp he
  have hKeys (hmn' : m.1=n.1) : m=n := Prod.ext hmn' (mem_filter.mp hmn).2.2.1
  by_contra h
  have hL : z.2.1.1=[] := List.length_eq_zero_iff.mp (by omega)
  have hR : z.2.1.2=[] := List.length_eq_zero_iff.mp (by omega)
  have hM := congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.1) hObj
  have hN := congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.2) hObj
  exact (mem_filter.mp hmn).2.1 (hKeys (hM.trans (hL.trans (hR.symm.trans hN.symm))))

private theorem off_thin_dirty_signed_score_split (N d W : ℕ) (G : Graph) (base : Offer)
    (s : OffSecondSector) (P Q : DegreeGateHostMarkedObject→Prop)
    [DecidablePred P] [DecidablePred Q]
    (hCover : ∀ z∈offThinOriginalBank N d G,
      offThinRetainedSectorSelect N d W G base s z ↔ P z ∨ Q z)
    (hDis : ∀ z∈offThinOriginalBank N d G,P z → Q z → False) :
    offThinRetainedSectorHost N d W G base s=
      offThinNativeSignedSector N d G base (fun z=>decide (P z)) true+
      offThinNativeSignedSector N d G base (fun z=>decide (Q z)) true := by
  let O := offThinOriginalBank N d G
  let A := O.filter P
  let B := O.filter Q
  let S := O.filter (offThinRetainedSectorSelect N d W G base s)
  have hUnion : S=A∪B := by
    ext z
    by_cases hz : z∈O
    · simpa only [S,A,B,mem_union,mem_filter,hz,true_and] using hCover z hz
    · simp only [S,A,B,mem_union,mem_filter,hz,false_and,or_self]
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun z hA hB=>?_)
    obtain ⟨hZ,hP⟩ := mem_filter.mp hA
    exact hDis z hZ hP (mem_filter.mp hB).2
  let F (R : Finset DegreeGateHostMarkedObject) (b : ℝ) :=
    (1-b)*offNativeRetainedDialScore N d G R (offShortReleaseActualGradient N base G) b
  have hCont (R : Finset DegreeGateHostMarkedObject) : Continuous (F R) := by
    have hRow : Continuous (fun b=>offNativeRetainedDialScore N d G R
        (offShortReleaseActualGradient N base G) b) := by
      simpa only [offNativeRetainedDialScore,mul_div_assoc] using
        ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
          (off_native_retained_signed_dial_continuous N d G R (offShortReleaseActualGradient N base G) 1))
    exact ((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).sub continuous_id).mul hRow
  unfold offThinRetainedSectorHost
  rw [off_thin_original_cell_bank_score N d G base (offThinRetainedSectorSelect N d W G base s),
    off_thin_original_cell_bank_score N d G base P,off_thin_original_cell_bank_score N d G base Q]
  change (∫ b in (0:ℝ)..1,F S b)=(∫ b in (0:ℝ)..1,F A b)+(∫ b in (0:ℝ)..1,F B b)
  rw [←intervalIntegral.integral_add ((hCont A).intervalIntegrable _ _) ((hCont B).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro b _
  unfold F offNativeRetainedDialScore
  rw [hUnion,Finset.sum_union hAB,mul_add,add_div,mul_add]

private theorem off_thin_shared_dirty_original_signed_split (N d W : ℕ) (G : Graph)
    (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d W G base .sharedDirty=
      offThinNativeSignedSector N d G base (fun z=>decide (offThinRepeatedOwnerSelect true false N d G base z)) true+
      offThinNativeSignedSector N d G base (fun z=>decide (offThinRepeatedOwnerSelect true true N d G base z)) true := by
  apply off_thin_dirty_signed_score_split
  · intro z hz
    have hN := off_thin_original_bank_native N d G hG z hz
    have hp := off_thin_dirty_original_count_pos N d G z hN
    have hPart := (off_thin_shared_dirty_owner_partition N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) W G base).2
    have hTag : offThinOriginalMarkTag N d W G base z=.sharedDirty ↔
        offThinRepeatedSelect true false N d G base z ∨ offThinRepeatedSelect true true N d G base z := by
      change _ ↔ z∈offNativeSharedUnequalActualRoster N d z.2.1.1.length z.2.1.2.length
          (longInjectiveCommonCount z) G base ∨
        z∈offNativeMultiEqualActualRoster N d z.2.1.1.length z.2.1.2.length
          (longInjectiveCommonCount z) G base
      rw [←Finset.mem_union,hPart,mem_filter]
      simp only [hN,true_and]
    unfold offThinRetainedSectorSelect offThinRepeatedOwnerSelect
    rw [hTag]
    constructor
    · rintro ⟨hc,h|h⟩
      · exact Or.inl ⟨h,hp,hc⟩
      · exact Or.inr ⟨h,hp,hc⟩
    · rintro (⟨h,_,hc⟩|⟨h,_,hc⟩)
      · exact ⟨hc,Or.inl h⟩
      · exact ⟨hc,Or.inr h⟩
  · intro z _ hA hB
    have hPart := (off_thin_shared_dirty_owner_partition N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) W G base).1
    exact (Finset.disjoint_left.mp hPart) hA.1 hB.1

private theorem off_thin_disjoint_dirty_original_signed_split (N d W : ℕ) (G : Graph)
    (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d W G base .disjointDirty=
      offThinNativeSignedSector N d G base (fun z=>decide (offThinRepeatedOwnerSelect false false N d G base z)) true+
      offThinNativeSignedSector N d G base (fun z=>decide (offThinRepeatedOwnerSelect false true N d G base z)) true := by
  apply off_thin_dirty_signed_score_split
  · intro z hz
    have hN := off_thin_original_bank_native N d G hG z hz
    unfold offThinRetainedSectorSelect offThinRepeatedOwnerSelect
    rw [off_thin_disjoint_dirty_owner_iff N d W G base z hN]
    simp only [offThinRepeatedMin,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨hc,(h|h),hp⟩
      · exact Or.inl ⟨h,hp,hc⟩
      · exact Or.inr ⟨h,hp,hc⟩
    · rintro (⟨h,hp,hc⟩|⟨h,hp,hc⟩)
      · exact ⟨hc,Or.inl h,hp⟩
      · exact ⟨hc,Or.inr h,hp⟩
  · intro z _ hA hB
    have hNe : degreeGateWordEnd z.1 z.2.1.1≠degreeGateWordEnd z.1 z.2.1.2 := by
      have hz := hA.1
      change z∈offNativeMultiDisjointActualRoster false N d z.2.1.1.length z.2.1.2.length
        (longInjectiveCommonCount z) G base at hz
      obtain ⟨w,hw,he⟩ := mem_map.mp hz
      change w.val=z at he
      rw [←he]
      exact (mem_filter.mp hw).2.2.2.1
    have hEq : degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2 := by
      have hz := hB.1
      change z∈offNativeMultiDisjointActualRoster true N d z.2.1.1.length z.2.1.2.length
        (longInjectiveCommonCount z) G base at hz
      obtain ⟨w,hw,he⟩ := mem_map.mp hz
      change w.val=z at he
      rw [←he]
      exact (mem_filter.mp hw).2.2.2.1
    exact hNe hEq

private theorem off_thin_minimal_disjoint_original_signed_split (equal : Bool) (N d W : ℕ)
    (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d W G base (offThinMinimalDisjointTag equal)=
      offThinNativeSignedSector N d G base (fun z=>decide (offThinMinimalOwnerSelect false equal N d G base z)) true+
      offThinNativeSignedSector N d G base (fun z=>decide (offThinMinimalOwnerSelect true equal N d G base z)) true := by
  apply off_thin_dirty_signed_score_split
  · intro z hz
    have hN := off_thin_original_bank_native N d G hG z hz
    unfold offThinRetainedSectorSelect offThinMinimalOwnerSelect
    rw [off_thin_original_minimal_disjoint_roster_iff equal N d W G base z hN]
    constructor
    · rintro ⟨hc,(h|h),hp⟩
      · exact Or.inl ⟨h,hp,hc⟩
      · exact Or.inr ⟨h,hp,hc⟩
    · rintro (⟨h,hp,hc⟩|⟨h,hp,hc⟩)
      · exact ⟨hc,Or.inl h,hp⟩
      · exact ⟨hc,Or.inr h,hp⟩
  · intro z _ hA hB
    have hPart := (off_native_minimal_disjoint_roster_partition equal N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G base).1
    exact (Finset.disjoint_left.mp hPart) hA.1 hB.1

private theorem off_thin_dirty_guarded_abs_add (r N i : ℕ) (F P Q : Graph→ℝ) (a b : ℝ)
    (hF : ∀ G,offLongRootJointGuard r N i G→F G=P G+Q G)
    (hP : ordinaryJointThinChargeMean r N i (fun G=>|P G|)≤a)
    (hQ : ordinaryJointThinChargeMean r N i (fun G=>|Q G|)≤b) :
    ordinaryJointThinChargeMean r N i (fun G=>|F G|)≤a+b := by
  unfold ordinaryJointThinChargeMean at hP hQ ⊢
  have hStep := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
    (fun G=>|F G|) (fun G=>|P G|+|Q G|) i 0 (physicalCompleteGraph N) (fun G hg=>by
      change |F G|≤|P G|+|Q G|
      rw [hF G (by simpa only [Nat.zero_add] using hg)]
      exact abs_add_le _ _)
  rw [degree_gate_guarded_mean_add] at hStep
  exact hStep.trans (add_le_add hP hQ)

def offThinRepeatedOwnerPrice (shared equal : Bool) (L N i : ℕ) : ℝ :=
  (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*offThinRepeatedWidth shared equal L N i

def offThinRetainedDirtyTags : Finset OffSecondSector :=
  {.sharedDirty,.disjointDirty,.disjointOne,.disjointTwo}

def offThinRetainedDirtyPrice (L : ℕ) (s : OffSecondSector) (N i : ℕ) : ℝ :=
  match s with
  | .sharedDirty => offThinRepeatedOwnerPrice true false L N i+offThinRepeatedOwnerPrice true true L N i
  | .disjointDirty => offThinRepeatedOwnerPrice false false L N i+offThinRepeatedOwnerPrice false true L N i
  | .disjointOne | .disjointTwo => offNativeMinimalDisjointJointPrice false L N i+
      offNativeMinimalDisjointJointPrice true L N i
  | _ => 0

private theorem off_thin_repeated_coarse_annealed (shared : Bool) (r W L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,
      let s : OffSecondSector := if shared then .sharedDirty else .disjointDirty
      ordinaryJointThinChargeMean r N i (fun G=>|offThinRetainedSectorHost N d W G base s|)≤
        offThinRetainedDirtyPrice L s N i := by
  filter_upwards [off_thin_original_repeated_annealed shared false r L base,
    off_thin_original_repeated_annealed shared true r L base] with N hP hQ
  intro i hi
  obtain ⟨D₁,hP⟩ := hP i hi
  obtain ⟨D₂,hQ⟩ := hQ i hi
  refine ⟨max D₁ D₂,?_⟩
  intro d hd
  have hP' := hP d ((le_max_left _ _).trans hd)
  have hQ' := hQ d ((le_max_right _ _).trans hd)
  let P (G : Graph) := offThinNativeSignedSector N d G base
    (fun z=>decide (offThinRepeatedOwnerSelect shared false N d G base z)) true
  let Q (G : Graph) := offThinNativeSignedSector N d G base
    (fun z=>decide (offThinRepeatedOwnerSelect shared true N d G base z)) true
  let s : OffSecondSector := if shared then .sharedDirty else .disjointDirty
  have hF (G : Graph) (hg : offLongRootJointGuard r N i G) :
      offThinRetainedSectorHost N d W G base s=P G+Q G := by
    cases shared
    · exact off_thin_disjoint_dirty_original_signed_split N d W G base hg.1.2.2
    · exact off_thin_shared_dirty_original_signed_split N d W G base hg.1.2.2
  have H := off_thin_dirty_guarded_abs_add r N i
    (fun G=>offThinRetainedSectorHost N d W G base s) P Q _ _ hF hP' hQ'
  cases shared <;> exact H

private theorem off_thin_minimal_coarse_annealed (equal : Bool) (r W L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i
        (fun G=>|offThinRetainedSectorHost N d W G base (offThinMinimalDisjointTag equal)|)≤
        offThinRetainedDirtyPrice L (offThinMinimalDisjointTag equal) N i := by
  filter_upwards [off_thin_original_minimal_disjoint_annealed false equal r L base,
    off_thin_original_minimal_disjoint_annealed true equal r L base] with N hP hQ
  intro i hi
  obtain ⟨D₁,hP⟩ := hP i hi
  obtain ⟨D₂,hQ⟩ := hQ i hi
  refine ⟨max D₁ D₂,?_⟩
  intro d hd
  let P (G : Graph) := offThinNativeSignedSector N d G base
    (fun z=>decide (offThinMinimalOwnerSelect false equal N d G base z)) true
  let Q (G : Graph) := offThinNativeSignedSector N d G base
    (fun z=>decide (offThinMinimalOwnerSelect true equal N d G base z)) true
  have H := off_thin_dirty_guarded_abs_add r N i
    (fun G=>offThinRetainedSectorHost N d W G base (offThinMinimalDisjointTag equal)) P Q _ _
    (fun G hg=>off_thin_minimal_disjoint_original_signed_split equal N d W G base hg.1.2.2)
    (hP d ((le_max_left _ _).trans hd)) (hQ d ((le_max_right _ _).trans hd))
  cases equal <;> exact H

/-- All four exact coarse scores are paid at every depth above one
pre-rank floor, on the same actual thin guarded host law. -/
theorem off_thin_retained_dirty_host_payments (r W L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
      ∀ s∈offThinRetainedDirtyTags,
        ordinaryJointThinChargeMean r N i (fun G=>|offThinRetainedSectorHost N d W G base s|)≤
          offThinRetainedDirtyPrice L s N i := by
  let Ready (N i d₀ : ℕ) : Prop := ∀ d≥d₀,∀ s∈offThinRetainedDirtyTags,
    ordinaryJointThinChargeMean r N i (fun G=>|offThinRetainedSectorHost N d W G base s|)≤
      offThinRetainedDirtyPrice L s N i
  have hReady : ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ d₀,Ready N i d₀ := by
    filter_upwards [off_thin_repeated_coarse_annealed true r W L base,
      off_thin_repeated_coarse_annealed false r W L base,
      off_thin_minimal_coarse_annealed false r W L base,
      off_thin_minimal_coarse_annealed true r W L base] with N hS hD hO hT
    intro i hi
    obtain ⟨S,hS⟩ := hS i hi
    obtain ⟨D,hD⟩ := hD i hi
    obtain ⟨O,hO⟩ := hO i hi
    obtain ⟨T,hT⟩ := hT i hi
    refine ⟨max (max S D) (max O T),?_⟩
    intro d hd s hs
    have hS' := hS d ((le_max_left S D).trans ((le_max_left _ _).trans hd))
    have hD' := hD d ((le_max_right S D).trans ((le_max_left _ _).trans hd))
    have hO' := hO d ((le_max_left O T).trans ((le_max_right _ _).trans hd))
    have hT' := hT d ((le_max_right O T).trans ((le_max_right _ _).trans hd))
    simp only [offThinRetainedDirtyTags,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with (rfl|rfl|rfl|rfl)
    · exact hS'
    · exact hD'
    · exact hO'
    · exact hT'
  let D (N i : ℕ) := if h : ∃ d₀,Ready N i d₀ then h.choose else 0
  refine ⟨D,?_⟩
  filter_upwards [hReady] with N hReady
  intro i hi d hd s hs
  have H := hReady i hi
  exact H.choose_spec d (by simpa only [D,dif_pos H] using hd) s hs

private theorem off_thin_repeated_owner_full_grid_small (shared equal : Bool) (L : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),offThinRepeatedOwnerPrice shared equal L N i)/
      (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  cases shared
  · exact off_native_multi_disjoint_actual_harmonic L
  · cases equal
    · have H := (off_native_nested_left_actual_harmonic L).const_mul (4:ℝ)
      rw [mul_zero] at H
      convert H using 1
      funext N
      unfold offThinRepeatedOwnerPrice offThinRepeatedWidth
      simp only [↓reduceIte,Bool.false_eq_true]
      simp_rw [show ∀ x y : ℝ,x*(4*y)=4*(x*y) from fun x y=>by ring]
      rw [←Finset.mul_sum,mul_div_assoc]
    · exact off_native_multi_equal_actual_harmonic L

private theorem off_thin_dirty_owner_prices_nonneg (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i∈range (lowerCommonSteps N),
      (∀ shared equal,0≤offThinRepeatedOwnerPrice shared equal L N i) ∧
      (∀ extra,0≤offNativeMinimalDisjointJointPrice extra L N i) := by
  filter_upwards [off_short_release_actual_harmonic_grid] with N hN
  intro i hi
  have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast (mem_range.mp hi).le
  have hMass : 0≤lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hN.1,hiR]
  have hDensity : 0≤wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold wheelCutDensity
    positivity
  have hC : 0≤offShortReleaseGradientBound N i := by
    unfold offShortReleaseGradientBound bflSignedWeight
    positivity
  have hD : 0≤offShortReleaseLiveFloor N i := by
    change 0≤(lowerCommonM₀ N-3*(i:ℝ))*wheelCutDensity N (lowerCommonM₀ N) i/6
    positivity
  have hRatio : 0≤(2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i) := by positivity
  have hNested : 0≤offNativeNestedLeftStoppedWidth L N i := by
    unfold offNativeNestedLeftStoppedWidth degreeGateModelQ
    positivity
  have hMany : 0≤offNativeMultiDisjointWidth L N i := by
    unfold offNativeMultiDisjointWidth degreeGateModelQ
    positivity
  have hAux : 0≤degreeAuxMass N i := hMass
  have hAux₀ : 0≤degreeAuxMass N 0 := by simp [degreeAuxMass]
  refine ⟨?_,?_⟩
  · intro shared equal
    unfold offThinRepeatedOwnerPrice offThinRepeatedWidth
    apply mul_nonneg hRatio
    cases shared <;> cases equal <;> simp only [Bool.false_eq_true,↓reduceIte] <;> positivity
  · intro extra
    cases extra
    · change 0≤(2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        (64*((offShortReleaseCutoff L N:ℝ)+2)^9*offNativeNestedLeftStoppedWidth L N i)
      positivity
    · change 0≤(2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*offNativeTwoExtraBandWidth L N i
      apply mul_nonneg hRatio
      unfold offNativeTwoExtraBandWidth
      split
      · unfold offNativeMinimalTwoExtraWidth degreeGateModelQ
        positivity
      · exact le_rfl

private theorem off_thin_dirty_add_full_grid_small (P Q : ℕ→ℕ→ℝ)
    (hP : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),P N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hQ : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),Q N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),(P N i+Q N i))/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  simpa only [add_zero,←add_div,←Finset.sum_add_distrib] using hP.add hQ

theorem off_thin_retained_dirty_price_small (L : ℕ) (s : OffSecondSector)
    (hs : s∈offThinRetainedDirtyTags) :
    Tendsto (fun N=>(∑ i∈ordinaryThinBand N,offThinRetainedDirtyPrice L s N i)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0) := by
  apply off_thin_retained_window_sum_of_full_grid
  · filter_upwards [off_thin_dirty_owner_prices_nonneg L] with N hN
    intro i hi
    obtain ⟨hRep,hMin⟩ := hN i hi
    simp only [offThinRetainedDirtyTags,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with (rfl|rfl|rfl|rfl)
    · exact add_nonneg (hRep true false) (hRep true true)
    · exact add_nonneg (hRep false false) (hRep false true)
    · exact add_nonneg (hMin false) (hMin true)
    · exact add_nonneg (hMin false) (hMin true)
  · have hMin := off_thin_dirty_add_full_grid_small _ _
      (off_native_minimal_disjoint_joint_price_tendsto false L) (off_native_minimal_disjoint_joint_price_tendsto true L)
    simp only [offThinRetainedDirtyTags,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with (rfl|rfl|rfl|rfl)
    · exact off_thin_dirty_add_full_grid_small _ _
        (off_thin_repeated_owner_full_grid_small true false L) (off_thin_repeated_owner_full_grid_small true true L)
    · exact off_thin_dirty_add_full_grid_small _ _
        (off_thin_repeated_owner_full_grid_small false false L) (off_thin_repeated_owner_full_grid_small false true L)
    · exact hMin
    · exact hMin

/-- Absolute tails in the four actual retained coarse cells. The
caller supplies one common depth floor to the original sector atlas. -/
theorem off_thin_retained_dirty_path_tails (r W L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ (depth : ℕ→ℕ→ℕ),(∀ N i,D N i≤depth N i) →
      ∀ s∈offThinRetainedDirtyTags,OffThinRetainedSectorPathSmall r W base depth s := by
  obtain ⟨D,hPay⟩ := off_thin_retained_dirty_host_payments r W L base
  refine ⟨D,?_⟩
  intro depth hd s hs ε hε
  refine off_thin_joint_path_tail_of_host_means r
    (fun N i G=>offThinRetainedSectorHost N (depth N i) W G base s)
    (offThinRetainedDirtyPrice L s) ?_ (off_thin_retained_dirty_price_small L s hs) ε hε
  filter_upwards [hPay] with N hN
  exact fun i hi=>hN i hi (depth N i) (hd N i) s hs

#print axioms off_thin_retained_dirty_host_payments
#print axioms off_thin_retained_dirty_price_small
#print axioms off_thin_retained_dirty_path_tails
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
