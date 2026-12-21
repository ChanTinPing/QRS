module

public import TerminalDegreeLateEnergyWedgeCompare
public import BookPrivateCavitySameMStaticPositiveRootTemplateDegreeInput
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog FirstMoment IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

theorem late_degree_rootPay_range (n : ℕ) (base : Offer) (G : Graph) (v y : Fin n) :
    0≤lateDegreeRootPay n base G v y ∧ lateDegreeRootPay n base G v y≤1 := by
  unfold lateDegreeRootPay degreeGatePhysicalRootPay
  split
  · have ht := degree_gate_cover_limit_spec clockMeasure v.val y.val base (liveProposals (physicalCompleteOffers n) G)
    have pRange {X : Type} (L : OutcomeLaw X) (f : X→Bool) :
        0≤prob L f ∧ prob L f≤1 := by
      unfold prob
      have b (x : X) : 0≤bit (f x) ∧ bit (f x)≤1 := by unfold bit; split <;> norm_num
      refine ⟨sum_nonneg (fun w hw=>mul_nonneg (L.weight_nonneg w hw) (b w).1),?_⟩
      calc
        _ ≤ ∑ w∈L.outcomes,L.weight w := sum_le_sum (fun w hw=>
          mul_le_of_le_one_right (L.weight_nonneg w hw) (b w).2)
        _ = 1 := L.total
    have range (j : ℕ) :
        let R := degreeGateFiniteRoot (degreeGateCoverStart v.val y.val base)
          (liveProposals (physicalCompleteOffers n) G) (0,1) (fun _=>true) j
        0≤R ∧ R≤1 := by unfold degreeGateFiniteRoot degreeGateRankMass; exact pRange _ _
    exact ⟨ge_of_tendsto' ht (fun j=>(range j).1),le_of_tendsto' ht (fun j=>(range j).2)⟩
  · norm_num

theorem late_degree_thin_cut_live {a : ℝ} (ha : 0<a) {n : ℕ} (hn : 12≤n)
    (G : Graph) (h : t4ActualGood n a (lowerCommonSteps n) G) :
    (liveProposals (physicalCompleteOffers n) G).Nonempty := by
  obtain ⟨⟨_,hq,hRows⟩,_⟩ := h.1
  obtain ⟨_,hM,_⟩ := complete_accepted_geometry hq
  have hReal : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hCorr := integer_cut_polynomial_corridor (by norm_num [sharedCutEta] : 0≤sharedCutEta)
    (by norm_num [sharedCutEta]) hn
  have hp : 0<t4CutP n := (Real.rpow_pos_of_pos hReal _).trans_le hCorr.1
  have hD : 0<lowerCommonD n := (Real.rpow_pos_of_pos hReal _).trans_le hCorr.2.2.1
  have hBase : 0<lowerCommonM₀ n := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hm : lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)=lowerCommonM₀ n*t4CutP n := by
    change _ = lowerCommonM₀ n*((lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))/lowerCommonM₀ n)
    field_simp [hBase.ne']
  have hCardReal : 0<(G.toFinset.card:ℝ) := by rw [hM,hm]; positivity
  have hCard : 0<G.toFinset.card := by exact_mod_cast hCardReal
  obtain ⟨e,he⟩ := card_pos.mp hCard
  have hRow := hRows e he
  rw [lowerCommonM₀_matches_completeMass,←lowerCommonD_matches_wheelDensity] at hRow
  have hLt : (n:ℝ)^(-a)<1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (show 1<n by omega)) (by linarith)
  by_contra hEmpty
  have h0 : liveProposals (physicalCompleteOffers n) G=∅ := not_nonempty_iff_eq_empty.mp hEmpty
  rw [h0] at hRow
  simp only [edgeHitChoices,filter_empty,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_pos hD] at hRow
  exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hLt hD)) hRow

theorem late_degree_cut_diagonal {a : ℝ} {n : ℕ} (hn : 12≤n)
    (G : Graph) (h : t4ActualGood n a (lowerCommonSteps n) G) :
    (∑ v : Fin n,((lateDegreeHostRow n G v).card:ℝ)) ≤ 6*(n:ℝ)^(3/2+sharedCutEta) := by
  obtain ⟨⟨_,hq,_⟩,_⟩ := h.1
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hq
  have hx : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hCorr := integer_cut_polynomial_corridor (by norm_num [sharedCutEta] : 0≤sharedCutEta)
    (by norm_num [sharedCutEta]) hn
  have hp : 0<t4CutP n := (Real.rpow_pos_of_pos hx _).trans_le hCorr.1
  have hHi : t4CutP n≤2*(n:ℝ)^(sharedCutEta-1/2) := by
    rw [Real.rpow_sub hx,←mul_div_assoc]
    exact hCorr.2.1
  have hA : (n:ℝ)^(-canonicalBFLError)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1
      (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
  have hEach (v : Fin n) : ((lateDegreeHostRow n G v).card:ℝ)≤3*((n:ℝ)*t4CutP n) := by
    change ((degreeSite (degreePhysicalGraph n G) v).card:ℝ)≤_
    rw [degree_physical_row_exact G hND (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2)]
    have hDeg := (abs_lt.mp (t4_cut_degree_uniform n a G h v.val v.isLt)).2
    have hN : 0≤(n:ℝ)*t4CutP n := by positivity
    nlinarith only [hDeg,mul_le_mul_of_nonneg_right hA hN]
  calc
    _ ≤ ∑ _v : Fin n,3*((n:ℝ)*t4CutP n) := sum_le_sum (fun v _=>hEach v)
    _ = (n:ℝ)*(3*((n:ℝ)*t4CutP n)) := by simp
    _ ≤ (n:ℝ)*(3*((n:ℝ)*(2*(n:ℝ)^(sharedCutEta-1/2)))) := by gcongr
    _ = _ := by
      have hP : (n:ℝ)*(n:ℝ)*(n:ℝ)^(sharedCutEta-1/2)=(n:ℝ)^(3/2+sharedCutEta) := by
        rw [←pow_two,←Real.rpow_natCast,←Real.rpow_add hx]
        congr 1
        push_cast
        ring
      linarith only [hP]

#print axioms late_degree_thin_cut_live
#print axioms late_degree_cut_diagonal
end
end JSP960.TerminalDegreeAdaptive
