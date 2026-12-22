module

public import TrueFourCycleNonincidentFixedTemplate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option exponentiation.threshold 1520 in
set_option maxHeartbeats 520000 in
/-- Fixed four-root template, fixed observed live-rim pattern. Fully
averaged physical nonincident change at a deterministic cutoff; its
two sections are separately priced by their own physical seeds. -/
theorem eventually_fixed_native_double_marginal :
    ∀ᶠ n : ℕ in atTop,∀ (roots : Finset ℕ) (e : Edge) (rim live : Finset Edge)
      (_hSub : live⊆rim) (_hRim : rim.card≤4) (_he : e∈live)
      (A B : NativeNonincidentTemplate n roots e live) (_hne : A.pivot≠B.pivot)
      (_hAP : A.partner≠e) (_hBP : B.partner≠e)
      (opp : Edge) (_hOpp₁ : opp∈A.pivot.edges) (_hOpp₂ : opp∈B.pivot.edges)
      (_hChord₁ : ∃ c∈faceEdges A.pivot,c∉rim)
      (_hChord₂ : ∃ c∈faceEdges B.pivot,c∉rim)
      (s : ℝ) (_hs : s≤1),
    let T := physicalCompleteOffers n
    let G := physicalCompleteGraph n
    let H := lowerCommonSteps n
    let Q := prefixLaw T H G
    let good (h : PrefixTrace H) := traceGood (nativeC4Strong n) 0 G h
    let k := nativeTerminalDepth n
    let D := lowerCommonD n
    let q := paddedPrefixDensity (nativeTerminalWidth n) H n (lowerCommonM₀ n)
      ((n:ℝ)^(-nativeC4CutA)) (lowerCommonEll n)
    let C := 1+2*D
    let θ := (1+3*(n:ℝ)^(-nativeC4CutA/4))^2*timeBudget D
    let W := 81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
      C^1520*Real.exp (3*((n:ℝ)*q^2)*θ)
    let d (h : PrefixTrace H) : ℝ :=
      let g := host G h
      let os := nativeNonincidentDoubleMask (suffixCatalog T g) roots A.pivot B.pivot
      let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
      let off := os.filter fun f=>decide (f≠A.pivot ∧ f≠B.pivot)
      if live⊆within roots g.toFinset then
        |(μ {x | e∈(scan g (openedOrder os (forwardNamedPrio x) s)).1}).toReal-
          (μ {x | e∈(scan g (openedOrder off (forwardNamedPrio x) s)).1}).toReal|
      else 0
    (∑ h∈Q.outcomes,Q.weight h*(if good h then d h else 0))≤
      2*q^(live.card+2)*W+8*(n:ℝ)^(-20:ℝ)+4*(n:ℝ)^(-16:ℝ) := by
  classical
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_nonincident_native_prefix_bound,
    eventual_nonincident_native_scales δ native_c4_cut_a_pos hδ] with n hN hQ
  intro roots e rim live hSub hRim he A B hne hAP hBP opp hOpp₁ hOpp₂ hChord₁ hChord₂ s hs
    T G H Q good k D q C θ W d
  have hSeedA := (nonincident_rim_pivot_seed_card rim live A.pivot hSub hRim hChord₁).2
  have hSeedB := (nonincident_rim_pivot_seed_card rim live B.pivot hSub hRim hChord₂).2
  obtain ⟨HA,hPriceA⟩ := hN A.pivot A.complete e A.partner A.seed A.y s (hs.trans (by norm_num))
    A.partnerFace A.yNot A.yEnd A.four (Ne.symm hAP) hSeedA
  obtain ⟨HB,hPriceB⟩ := hN B.pivot B.complete e B.partner B.seed B.y s (hs.trans (by norm_num))
    B.partnerFace B.yNot B.yEnd B.four (Ne.symm hBP) hSeedB
  let cfg (X : NativeNonincidentTemplate n roots e live)
      (HX : ∀ h : PrefixTrace H,good h→NativeTerminalEndpoint n nativeC4CutA T (host G h))
      (h : PrefixTrace H) : Option (NativeNonincidentCase _ X.off X.pivot (host G h) X.seed X.y n) :=
    if hh : good h ∧ live⊆within roots (host G h).toFinset ∧ Eligible (host G h) X.pivot then
      some (X.config _ (HX h hh.1) (Finset.mem_filter.mp (hh.2.1 he)).1 hh.2.1 hh.2.2)
    else none
  let os (h : PrefixTrace H) := nativeNonincidentDoubleMask (suffixCatalog T (host G h)) roots A.pivot B.pivot
  have hRoll := nonincident_actual_two_prices_against_prefix Q good A.off B.off A.pivot B.pivot
    e opp A.seed B.seed A.y B.y n (host G) os s hs (cfg A HA) (cfg B HB) d hne hOpp₁ hOpp₂
    (by intro h _ _; dsimp [d,os]; split; exact le_rfl; exact abs_nonneg _) (by
      intro h hh hGood hd
      let g := host G h
      let full := suffixCatalog T g
      have hLive : live⊆within roots g.toFinset := by
        by_contra hNo
        change 0<(if live⊆within roots g.toFinset then _ else 0) at hd
        simp [hNo] at hd
      have hEdge : e∈g.toFinset := (Finset.mem_filter.mp (hLive he)).1
      have hOsN : (os h).Nodup := (Finset.nodup_toList _).filter _
      have hMask := native_double_mask_one_face full roots A.pivot B.pivot hne A.pivIn B.pivIn
      by_cases hA : Eligible g A.pivot
      · let KA := A.config g (HA h hGood) hEdge hLive hA
        have hKA : cfg A HA h=some KA := by simp [cfg,hGood,hLive,hA,KA,g]
        have hRA := native_template_config_roster A g (HA h hGood) hEdge hLive hA
        by_cases hB : Eligible g B.pivot
        · let KB := B.config g (HB h hGood) hEdge hLive hB
          have hKB : cfg B HB h=some KB := by simp [cfg,hGood,hLive,hB,KB,g]
          have hRB := native_template_config_roster B g (HB h hGood) hEdge hLive hB
          exact Or.inl ⟨KA,KB,hKA,hKB,hRA.trans hMask.1,hRB.trans hMask.2,hOsN,
            (HA h hGood).nodup,rfl,rfl⟩
        · obtain ⟨hRo,hOff⟩ := native_double_mask_off_if_second_absent full roots A.pivot B.pivot
            hne A.pivIn B.pivIn (native_no_pivot_in_suffix g B.pivot hB)
          have hRK : os h=KA.os := hRo.trans hRA.symm
          exact Or.inr (Or.inl ⟨KA,hKA,hRK,rfl,hOff.trans (by rw [←hRK])⟩)
      · by_cases hB : Eligible g B.pivot
        · let KB := B.config g (HB h hGood) hEdge hLive hB
          have hKB : cfg B HB h=some KB := by simp [cfg,hGood,hLive,hB,KB,g]
          have hRB := native_template_config_roster B g (HB h hGood) hEdge hLive hB
          obtain ⟨hRo,hOff⟩ := native_double_mask_off_if_second_absent full roots B.pivot A.pivot
            hne.symm B.pivIn A.pivIn (native_no_pivot_in_suffix g A.pivot hA)
          have hSym : nativeNonincidentDoubleMask full roots B.pivot A.pivot=os h := by
            simp only [os,full,g,nativeNonincidentDoubleMask,or_comm]
          rw [hSym] at hRo hOff
          have hRK : os h=KB.os := hRo.trans hRB.symm
          refine Or.inr (Or.inr ⟨KB,hKB,hRK,rfl,?_⟩)
          simpa only [and_comm,hRK] using hOff
        · have hOff := native_double_mask_off_if_neither_present full roots A.pivot B.pivot
            (native_no_pivot_in_suffix g A.pivot hA) (native_no_pivot_in_suffix g B.pivot hB)
          unfold full g at hOff
          unfold g at hLive
          have hz : d h=0 := by simp only [d,ite_eq_left hLive,hOff,sub_self,abs_zero]
          exact False.elim ((ne_of_gt hd) hz))
  have expand (X : NativeNonincidentTemplate n roots e live)
      (HX : ∀ h : PrefixTrace H,good h→NativeTerminalEndpoint n nativeC4CutA T (host G h))
      (h : PrefixTrace H) (x : ClockWithout X.off→ℝ) :
      (good h ∧ ∃ K,cfg X HX h=some K ∧ nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e) →
      (∃ hg : good h,∃ hT : Eligible (host G h) X.pivot,
       ∃ he : e∈(host G h).toFinset,∃ hf : X.partner∈(host G h).toFinset,
       ∃ hSeed : X.seed⊆within (faceVerts X.pivot∪{X.y}) (host G h).toFinset,
       let K := real_nonincident_native_config X.complete (HX h hg) hT ⟨e,he⟩ ⟨X.partner,hf⟩
         X.partnerFace X.yNot X.yEnd hSeed X.four
       nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e) := by
    rintro ⟨hg,K,hK,hDif⟩
    by_cases hL : good h ∧ live⊆within roots (host G h).toFinset ∧ Eligible (host G h) X.pivot
    · have he' := (Finset.mem_filter.mp (hL.2.1 he)).1
      have hf' := (Finset.mem_filter.mp ((native_pivot_faceEdges_within _ _ _ hL.2.2 X.pivIn) X.partnerFace)).1
      have hS : X.seed⊆within (faceVerts X.pivot∪{X.y}) (host G h).toFinset := by
        rw [X.rootsEq]
        exact Finset.union_subset hL.2.1 (native_pivot_faceEdges_within _ _ _ hL.2.2 X.pivIn)
      have hK' : X.config _ (HX h hL.1) he' hL.2.1 hL.2.2=K :=
        Option.some.inj (by simpa only [cfg,dite_eq_left hL] using hK)
      subst K
      exact ⟨hg,hL.2.2,he',hf',hS,hDif⟩
    · simp [cfg,hL] at hK
  -- Monotonicity here only enlarges each fully specified raw event;
  -- it never conditions away histories on which its pivot is absent.
  have hEnlarge {I : Type} [Fintype I] (off : I)
      (j : Fintype (ClockWithout off)) (U V : PrefixTrace H→(ClockWithout off→ℝ)→Prop) (h : ∀ w x,U w x→V w x) :
      mixedClockMass Q (fun _=>@PriorityClockLaw.clockMeasure _
        (@Subtype.fintype I (fun u=>u≠off) (fun u=>@instDecidableNot (u=off) (Classical.propDecidable _)) _)
        clockMeasure) (fun w=>{x | U w x}) ≤
      mixedClockMass Q (fun _=>@PriorityClockLaw.clockMeasure _ j clockMeasure) (fun w=>{x | V w x}) := by
    rw [Subsingleton.elim j
      (@Subtype.fintype I (fun u=>u≠off) (fun u=>@instDecidableNot (u=off) (Classical.propDecidable _)) _)]
    unfold mixedClockMass
    exact Finset.sum_le_sum fun w hw=>mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
        (measure_mono (fun x hx=>h w x hx))) (Q.weight_nonneg w hw)
  have hJA := hEnlarge (I:=OfferType T.toList × Bool) A.off inferInstance _ _ (expand A HA)
  have hJB := hEnlarge (I:=OfferType T.toList × Bool) B.off inferInstance _ _ (expand B HB)
  obtain ⟨hq,hq₁,_,_,_,_,_⟩ := hQ
  have hPowA := nonincident_rim_pivot_seed_pow rim live A.pivot hSub hRim hChord₁ q hq hq₁
  have hPowB := nonincident_rim_pivot_seed_pow rim live B.pivot hSub hRim hChord₂ q hq hq₁
  have hw : 0≤W := by
    dsimp [W,C,D]
    have hD : 0≤lowerCommonD n := by unfold lowerCommonD actualCodegreeTarget; positivity
    positivity
  have hA' := hJA.trans hPriceA
  have hB' := hJB.trans hPriceB
  refine hRoll.trans ((add_le_add hA' hB').trans ?_)
  have hCombine (A B C P Q R S T : ℝ) (hP : P≤R) (hQ : Q≤R) (hW : 0≤C*S*T) :
      (4*A+2*B+C*P*S*T)+(4*A+2*B+C*Q*S*T)≤2*R*(C*S*T)+8*A+4*B := by
    linarith only [mul_le_mul_of_nonneg_right hP hW,mul_le_mul_of_nonneg_right hQ hW]
  exact hCombine _ _ _ _ _ _ _ _ hPowA hPowB hw

end
end JSP960.TrueFourCycle
