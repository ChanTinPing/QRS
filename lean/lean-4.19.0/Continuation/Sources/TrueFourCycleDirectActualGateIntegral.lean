module

public import TrueFourCycleDirectNativeMixedBudget
public import TrueFourCycleDirectDebtLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

structure DirectCrossPrice (n : ℕ) (V : Finset ℕ) (Z : Offer) (e : Edge) where
  vertex : ℕ
  partner : Edge
  complete : Z∈physicalCompleteOffers n
  partnerFace : partner∈faceEdges Z
  absent : vertex∉faceVerts Z
  onEdge : vertex=e.1 ∨ vertex=e.2
  disjoint : ({e.1,e.2,partner.1,partner.2}:Finset ℕ).card=4
  unequal : e≠partner
  roots : faceVerts Z∪{vertex}=V

private theorem direct_real_mixed_clock_integrable (K : Finset Offer) (Z : Offer)
    (g : Graph) (e : Edge) : Integrable (rawGateMixedMean K Z g e 1) clockMeasure := by
  letI : IsProbabilityMeasure (PriorityClockLaw.clockMeasure clockMeasure : Measure (K→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  have hm : Measurable (rawGateMixedMean K Z g e 1) :=
    ((measurable_offMixedSurvival_joint K Z g e 1).stronglyMeasurable.integral_prod_left'
      (μ:=(PriorityClockLaw.clockMeasure clockMeasure : Measure (K→ℝ)))).measurable
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s=>by
    rw [Real.norm_eq_abs]
    unfold rawGateMixedMean
    exact (abs_integral_le_integral_abs).trans (by
      let ν : Measure (K→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
      letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
      have hM : Measurable (fun x : K→ℝ=>offMixedSurvival
          K.toList (rosterClock K x) Z g e 1 s) :=
        (measurable_offMixedSurvival_joint K Z g e 1).comp (measurable_id.prodMk measurable_const)
      have hi : Integrable (fun x : K→ℝ=>offMixedSurvival
          K.toList (rosterClock K x) Z g e 1 s) ν := integrable_scan_bit _ hM
      exact (integral_mono hi.abs (integrable_const (1:ℝ))
        (fun _=>pind_abs_le_one _)).trans_eq (by simp [ν]))

private theorem direct_gate_regroup_adds (c d e n : ℝ) :
    c+d+e+n+n+n+n=c+(d+e+4*n) := by ring

set_option exponentiation.threshold 1520 in
set_option maxHeartbeats 250000 in
/-- Annealed price for one actually enabled incident face on both-off
background. The four nuisance roots are individually assigned their
physical disjoint-edge partners, including the two short-time chords. -/
theorem eventually_direct_actual_gate_integral :
    ∀ᶠ n : ℕ in atTop,∀ (V : Finset ℕ) (_hV : V.card≤4)
      (S : Finset Edge) (_hS : S⊆tetraNamedSeed V) (_hS₃ : 3≤S.card) (_hS₆ : S.card≤6)
      (A B Z : Offer) (_hne : A≠B) (_hAv : faceVerts A⊆V) (_hBv : faceVerts B⊆V)
      (e f d opp : Edge)
      (_hOA : opp∈A.edges) (_hOB : opp∈B.edges) (_hAf : f∈A.edges) (_hBd : d∈B.edges)
      (_hE : Z.edges.toFinset=({e,f,d}:Finset Edge))
      (_hRoots : ∀ j : Fin 3,(![e,f,d] j : Edge)∈S)
      (_hED : Function.Injective (![e,f,d] : Fin 3→Edge))
      (_CA : DirectCrossPrice n V A e) (_CA' : DirectCrossPrice n V A d)
      (_CB : DirectCrossPrice n V B e) (_CB' : DirectCrossPrice n V B f),
      let G := physicalCompleteGraph n
      let T := physicalCompleteOffers n
      let H := lowerCommonSteps n
      let Q := prefixLaw T H G
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let η := 3*(n:ℝ)^(-nativeC4CutA/4)
      let q := paddedPrefixDensity (nativeTerminalWidth n) H n (lowerCommonM₀ n)
        ((n:ℝ)^(-nativeC4CutA)) (lowerCommonEll n)
      let θ := (1+η)^2*timeBudget D
      let nuisance := 4*(n:ℝ)^(-20:ℝ)+2*(n:ℝ)^(-16:ℝ)+
        81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*q^(S.card+1)*
          (1+2*D)^1520*Real.exp (3*((n:ℝ)*q^2)*θ)
      let M (h : PrefixTrace H) :=
        let g := host G h
        rawGateMixedMean (nativeNonincidentDoubleMask (suffixCatalog T g) V A B).toFinset Z g e 1
      (∑ h∈Q.outcomes,Q.weight h*
        (if traceGood (nativeC4Strong n) 0 G h ∧ within V (host G h).toFinset=S then
          ∫ s,M h s ∂clockMeasure else 0)) ≤
      q^S.card*((1+η)^3*benchmark D 1)*timeBudget D+
        (directDirtySeries n q D η S.card+(n:ℝ)^(-23:ℝ)+4*nuisance) := by
  classical
  filter_upwards [eventually_direct_actual_anneal,eventually_direct_nuisance_price,
    native_terminal_integer_bounds] with n hClean hNuis hNum
  intro V hV S hS hS₃ hS₆ A B Z hne hAv hBv e f d opp hOA hOB hAf hBd hE
    hRoots hED CA CA' CB CB' G T H Q k D η q θ nuisance M
  let ok (h : PrefixTrace H) := traceGood (nativeC4Strong n) 0 G h ∧ within V (host G h).toFinset=S
  let F (h : PrefixTrace H) (s : ℝ) := if ok h then M h s else 0
  have hD : 0<D := lt_of_lt_of_le zero_lt_one hNum.1
  have hI : ∀ h∈Q.outcomes,Integrable (F h) clockMeasure := by
    intro h _
    by_cases hG : ok h
    · simpa [F,hG,M] using direct_real_mixed_clock_integrable _ Z (host G h) e
    · simp [F,hG]
  have hPrice (U : Offer) (i : Edge) (C : DirectCrossPrice n V U i)
      (hi : i∈S) (t : ℝ) (ht : t≤1) :
      (∑ h∈Q.outcomes,Q.weight h*
        (if ok h then nativeDirectNuisanceDiff n V U i t h else 0))≤nuisance := by
    have h := hNuis U C.complete i C.partner S C.vertex t ht C.partnerFace C.absent
      C.onEdge C.disjoint C.unequal (by omega) hi
    simpa [ok,C.roots,nuisance,θ,η,q,k,D,H,T,G,Q] using h
  have hFix (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      (∑ h∈Q.outcomes,Q.weight h*F h s) ≤
      (q^S.card*((1+η)^3*benchmark D 1))*weight D s+
        (directDirtySeries n q D η S.card+(n:ℝ)^(-23:ℝ)+4*nuisance) := by
    have hs' : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have hCl := hClean V S hV hS hS₃ (![e,f,d]) hRoots s hs' true
      (fun _=>hED) (by simp)
    let p0 (h : PrefixTrace H) := nativeDirectOffMixedMass n V (![e,f,d]) s true h
    let p1 (h : PrefixTrace H) := nativeDirectNuisanceDiff n V A e 1 h
    let p2 (h : PrefixTrace H) := nativeDirectNuisanceDiff n V A d s h
    let p3 (h : PrefixTrace H) := nativeDirectNuisanceDiff n V B e 1 h
    let p4 (h : PrefixTrace H) := nativeDirectNuisanceDiff n V B f s h
    have hEq :
        (∑ h∈Q.outcomes,Q.weight h*F h s)≤
        ∑ h∈Q.outcomes,Q.weight h*(if ok h then p0 h else 0)+
        (∑ h∈Q.outcomes,Q.weight h*(if ok h then p1 h else 0))+
        (∑ h∈Q.outcomes,Q.weight h*(if ok h then p2 h else 0))+
        (∑ h∈Q.outcomes,Q.weight h*(if ok h then p3 h else 0))+
        (∑ h∈Q.outcomes,Q.weight h*(if ok h then p4 h else 0)) := by
      simp only [←Finset.sum_add_distrib,←mul_add]
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
      by_cases ho : ok h
      · simp only [F,ho,if_true]
        have hn := host_nodup G (completeInitial_nodup n) h
        have hM := native_direct_mixed_background_budget n V h A B Z hne hAv hBv
          e f d opp hOA hOB hAf hBd hE s hs.2 hn
        simpa only [M,p0,p1,p2,p3,p4,add_assoc] using hM
      · simp [F,ho]
    have h0 : (∑ h∈Q.outcomes,Q.weight h*(if ok h then p0 h else 0)) ≤
        q^S.card*((1+η)^3*benchmark D 1*weight D s) +
          directDirtySeries n q D η S.card+(n:ℝ)^(-23:ℝ) := by
      simpa only [decide_eq_true_eq, if_true, ok, p0, η, D, G, T, H, q, Q] using hCl
    have h1 := hPrice A e CA (by simpa using hRoots 0) 1 le_rfl
    have h2 := hPrice A d CA' (by simpa using hRoots 2) s hs.2
    have h3 := hPrice B e CB (by simpa using hRoots 0) 1 le_rfl
    have h4 := hPrice B f CB' (by simpa using hRoots 1) s hs.2
    calc
      _ ≤ q^S.card*((1+η)^3*benchmark D 1*weight D s) +
          directDirtySeries n q D η S.card+(n:ℝ)^(-23:ℝ) +
          nuisance+nuisance+nuisance+nuisance :=
        hEq.trans (add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4)
      _ = _ := by
        rw [direct_gate_regroup_adds, mul_assoc (q^S.card) ((1+η)^3*benchmark D 1) (weight D s)]
  have hInt := direct_annealed_time_budget Q F (q^S.card*((1+η)^3*benchmark D 1))
    (directDirtySeries n q D η S.card+(n:ℝ)^(-23:ℝ)+4*nuisance) D hD hI hFix
  refine le_trans ?_ hInt
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro h _
  change Q.weight h*(if ok h then (∫ s,M h s ∂clockMeasure) else 0)=_
  by_cases ho : ok h <;> simp [F,ho]

end
end JSP960.TrueFourCycle
