module

public import TrueFourCycleIndependentOffFreshFiniteRegularTwoSided
public import TrueFourCycleIndependentOffFreshUniformDepthSummable
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem off_fresh_finite_regular_offpath_at_depth (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)]
    (M : C(ClockWindow,(E×T)→ℝ))
    {h η ρ ε : ℝ} (hh : 0<h) (hρ : 0≤ρ) (hSmall : 3*ρ≤1/2) (hε : 0<ε)
    (hCal : ∀ u∈Set.Icc 0 (degreeGateNormHorizon h),∀ e,
      Real.exp (-η)≤Real.exp u*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) u ∧
      Real.exp u*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) u≤Real.exp η)
    (hHit : ∀ u∈Set.Icc 0 (degreeGateNormHorizon h),∀ e q,q∈C.offers e→
      0≤degreeGateNormalHit M h e q u ∧ degreeGateNormalHit M h e q u≤ρ) :
    ∀ n,dist (C.degreeGateDepthMap τ a n) M ≤
      ε*Real.exp (-degreeGateNormHorizon h)/((Fintype.card T:ℝ)+1) →
    ∀ (e : E) (D : Finset T),D⊆C.offers e→D.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      |(∏ q∈(C.offers e)\D,(1-C.degGateDepth τ a n e q t))-
        Real.exp (-(Real.log (1+2*h*t)/2))| ≤
        ((1+6*ρ)*Real.exp η-1+ε)*Real.exp (-(Real.log (1+2*h*t)/2)) := by
  intro n hn e D hD hm t ht
  let σ := ε*Real.exp (-degreeGateNormHorizon h)/((Fintype.card T:ℝ)+1)
  have hσ : 0<σ := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  let u := Real.log (1+2*h*t)/2
  obtain ⟨hu,hut⟩ := degree_gate_normal_log_clock h t hh ht
  have hρ1 : ρ≤1 := by linarith
  have hSim : ∀ q∈(C.offers e)\D, |C.degGateDepth τ a n e q t-degreeGateNormalHit M h e q u|≤σ := by
    intro q _
    unfold degreeGateNormalHit
    rw [hut,extendMap,clipTime_of_mem ht]
    change |(C.degreeGateDepthMap τ a n ⟨t,ht⟩) (e,q)-M ⟨t,ht⟩ (e,q)|≤σ
    rw [←Real.dist_eq]
    exact (pointwise_dist_le (C.degreeGateDepthMap τ a n) M ⟨t,ht⟩ e q).trans hn
  have hG := degree_gate_prod_unit_dist ((C.offers e)\D)
    (fun q=>1-C.degGateDepth τ a n e q t) (fun q=>1-degreeGateNormalHit M h e q u) hσ.le
    (fun q _=>by
      obtain ⟨hl,hr⟩ := degree_gate_depth_bounds C τ a n e q t ht
      change 1-C.degGateDepth τ a n e q t∈Set.Icc 0 1
      exact ⟨by linarith [ht.2],by linarith⟩)
    (fun q hq=>by
      obtain ⟨hl,hr⟩ := hHit u hu e q (mem_sdiff.mp hq).1
      change 1-degreeGateNormalHit M h e q u∈Set.Icc 0 1
      exact ⟨by linarith,by linarith⟩)
    (fun q hq=>by
      rw [show 1-C.degGateDepth τ a n e q t-(1-degreeGateNormalHit M h e q u)=
        -(C.degGateDepth τ a n e q t-degreeGateNormalHit M h e q u) by ring,abs_neg]
      exact hSim q hq)
  have h3 : (D.card:ℝ)≤3 := by exact_mod_cast hm
  have hSmallD : (D.card:ℝ)*ρ≤1/2 := (mul_le_mul_of_nonneg_right h3 hρ).trans hSmall
  have hCal' := degree_gate_relative_cavity_factor C M h u η ρ e D hD hρ hSmallD (hHit u hu e) (hCal u hu e) hρ1
  have hLim : |(∏ q∈(C.offers e)\D, (1-degreeGateNormalHit M h e q u))-Real.exp (-u)|≤
      ((1+6*ρ)*Real.exp η-1)*Real.exp (-u) := by
    unfold degreeGateRegularProduct at hCal'
    have hI : (inferInstance : DecidableEq T)=Classical.decEq T := Subsingleton.elim _ _
    rw [←hI] at hCal'
    have hK : 1+2*(D.card:ℝ)*ρ≤1+6*ρ := by nlinarith [mul_le_mul_of_nonneg_right h3 hρ]
    exact hCal'.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hK (Real.exp_pos η).le) 1)
      (Real.exp_pos (-u)).le)
  have hCard : (((C.offers e)\D).card:ℝ)≤Fintype.card T := by exact_mod_cast Finset.card_le_univ _
  have hσup : (((C.offers e)\D).card:ℝ)*σ≤ε*Real.exp (-u) := by
    calc
      _ ≤ ((Fintype.card T:ℝ)+1)*σ := mul_le_mul_of_nonneg_right (by linarith) hσ.le
      _ = ε*Real.exp (-degreeGateNormHorizon h) := by dsimp [σ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu.2)) hε.le
  calc
    _ ≤ |(∏ q∈(C.offers e)\D,(1-C.degGateDepth τ a n e q t))-
        (∏ q∈(C.offers e)\D,(1-degreeGateNormalHit M h e q u))| +
        |(∏ q∈(C.offers e)\D,(1-degreeGateNormalHit M h e q u))-Real.exp (-u)| :=
      abs_sub_le _ _ _
    _ ≤ ε*Real.exp (-u) + ((1+6*ρ)*Real.exp η-1)*Real.exp (-u) :=
      add_le_add (hG.trans hσup) hLim
    _ = _ := by ring

#print axioms off_fresh_finite_regular_offpath_at_depth
end
end JSP960.BookPrivateCavity
