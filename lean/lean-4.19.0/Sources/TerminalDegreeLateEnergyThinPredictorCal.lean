module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCalPrefix
public import TerminalDegreeLateEnergyThinPredictorSemigroup
public import TerminalDegreeLateEnergyPortableFinish
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set NormedSpace JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem degree_gate_portable_physical_cal_from_good {a cutoff : ℝ} (ha : 0<a)
    (hc0 : 0≤cutoff) (hc1 : cutoff≤1/2) (haε : a≤2*cutoff) (j : ℕ)
    (hj : 3≤2^(j+1)) (hSize : 1≤(2*cutoff)*((2^j-1:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤JSP960.BookSingleSurvival.IntegerCut.actualCut cutoff N, ∀ G, JSP960.TerminalDegreeAdaptive.lateDegreePortableGuard cutoff a j N i G →
      ∀ (b : ℝ≥0∞) [Fact (b≤1)],
      ∃ q,DegreeGatePhysicalRowCal N q G b (wheelCutDensity N (lowerCommonM₀ N) i)
        (1+20*(N:ℝ)^(-a/4)) := by
  have hA : (a/4)≤2*cutoff := by linarith
  have hReal : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [degree_gate_portable_actual_prefix_semigroup ha (show 0<a/16 by linarith) hc0 hc1 hA j hj hSize,
    hReal.eventually (degree_gate_actual_cal_numbers ha),eventually_ge_atTop (12:ℕ)] with N hSem hNums hN
  intro i hi G hG b hb
  let D := wheelCutDensity N (lowerCommonM₀ N) i
  let r := (N:ℝ)^(-a/4)
  let δ := (N:ℝ)^(-a)
  let P := (N:ℝ)^(a/16)
  let T := liveProposals (physicalCompleteOffers N) G
  have hT : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN hc0 hc1 i hi
  have hLo : (N:ℝ)^a≤D :=
    (Real.rpow_le_rpow_of_exponent_le hN1 haε).trans hD.2.2.1
  obtain ⟨hh,hr0,hr,hδ,hP,hSmall,hρ,hH⟩ := hNums D hLo hD.2.2.2
  by_cases hE : Nonempty (CutEdge G)
  · obtain ⟨e⟩ := hE
    have hδ1 : δ≤1 := by
      unfold δ
      rw [←Real.rpow_zero (N:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hLive (e : CutEdge G) :
        |((edgeHitChoices T e.val).card:ℝ)-D|≤δ*D :=
      hG.1.2.2 e.val e.2
    have hDef (e : CutEdge G) : |1-((edgeHitChoices T e.val).card:ℝ)/D|≤δ := by
      have h := div_le_div_of_nonneg_right (hLive e) hh.le
      rw [mul_div_cancel_right₀ _ hh.ne'] at h
      have hB : (D-((edgeHitChoices T e.val).card:ℝ))/D=1-((edgeHitChoices T e.val).card:ℝ)/D := by
        rw [sub_div,div_self hh.ne']
      rw [←hB,abs_div,abs_of_pos hh,abs_sub_comm]
      exact h
    have hUpper (e : CutEdge G) : ((edgeHitChoices T e.val).card:ℝ)/D≤2 := by
      linarith only [(abs_le.mp (hDef e)).1,hδ1]
    obtain ⟨q,hQ⟩ := degree_gate_physical_finite_cal N G b hh hr0 hr hδ (by norm_num)
      hP hr0 hSmall hρ (hSem i hi G hG.1 (by exact hG.2.2) e) hUpper hDef
    refine ⟨q,?_⟩
    intro τ hτ j hj f Z hZ t ht
    exact (hQ τ hτ j hj f Z hZ t ht).trans
      (mul_le_mul_of_nonneg_right hH (by unfold degreeGateModelQ; positivity))
  · exact ⟨0,fun _ _ _ _ e=>False.elim (hE ⟨e⟩)⟩

#print axioms degree_gate_portable_physical_cal_from_good
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
