module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeBranch
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_prod_unit_dist {I : Type*} (A : Finset I)
    (f g : I→ℝ) {ε : ℝ} (hε : 0≤ε)
    (hf : ∀ i∈A,f i∈Set.Icc 0 1) (hg : ∀ i∈A,g i∈Set.Icc 0 1)
    (hfG : ∀ i∈A,|f i-g i|≤ε) :
    |(∏ i∈A,f i)-(∏ i∈A,g i)|≤A.card*ε := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hf₀ := hf i (mem_insert_self _ _)
    have hg₀ := hg i (mem_insert_self _ _)
    have hfg := hfG i (mem_insert_self _ _)
    have hf' : ∀ j∈A,f j∈Set.Icc 0 1 := fun j hj=>hf j (mem_insert_of_mem hj)
    have hg' : ∀ j∈A,g j∈Set.Icc 0 1 := fun j hj=>hg j (mem_insert_of_mem hj)
    have hG := ih hf' hg' (fun j hj=>hfG j (mem_insert_of_mem hj))
    let F := ∏ j∈A,f j
    let G := ∏ j∈A,g j
    have hG₀ : 0≤G := Finset.prod_nonneg (fun j hj=>(hg' j hj).1)
    have hG₁ : G≤1 := Finset.prod_le_one (fun j hj=>(hg' j hj).1) (fun j hj=>(hg' j hj).2)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    change |f i*F-g i*G|≤_
    rw [show f i*F-g i*G=f i*(F-G)+(f i-g i)*G by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hf₀.1,abs_of_nonneg hG₀]
    have hA := mul_le_mul hf₀.2 hG (abs_nonneg _) (by positivity : 0≤(1:ℝ))
    have hB := mul_le_mul hfg hG₁ hG₀ hε
    change f i*|F-G|≤1*((A.card:ℝ)*ε) at hA
    linarith

theorem degree_gate_normal_log_clock (h t : ℝ) (hh : 0<h) (ht : t∈Set.Icc 0 1) :
    let u := Real.log (1+2*h*t)/2
    u∈Set.Icc 0 (degreeGateNormHorizon h) ∧ degreeGateTime h u=t := by
  intro u
  have hht : 0≤h*t := mul_nonneg hh.le ht.1
  have hP : 0<1+2*h*t := by linarith
  have hLo : 0≤Real.log (1+2*h*t) := Real.log_nonneg (by linarith)
  have hHi : Real.log (1+2*h*t)≤Real.log (1+2*h) :=
    Real.log_le_log hP (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hh.le])
  refine ⟨⟨by dsimp [u]; linarith,by dsimp [u,degreeGateNormHorizon]; linarith⟩,?_⟩
  unfold degreeGateTime u
  rw [show 2*(Real.log (1+2*h*t)/2)=Real.log (1+2*h*t) by ring,Real.exp_log hP]
  field_simp

theorem degree_gate_finite_offpath_window (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)]
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    {h η ρ ε : ℝ} (hh : 0<h) (hρ : 0≤ρ) (hSmall : 3*ρ≤1/2) (hε : 0<ε)
    (hCal : ∀ u∈Set.Icc 0 (degreeGateNormHorizon h),∀ e,
      Real.exp (-η)≤Real.exp u*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) u ∧
      Real.exp u*degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) u≤Real.exp η)
    (hHit : ∀ u∈Set.Icc 0 (degreeGateNormHorizon h),∀ e q,q∈C.offers e→
      0≤degreeGateNormalHit M h e q u ∧ degreeGateNormalHit M h e q u≤ρ) :
    ∃ N,∀ n≥N,∀ (e : E) (D : Finset T),D⊆C.offers e→D.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      (∏ q∈(C.offers e)\D,(1-C.degGateDepth τ a n e q t)) ≤
        ((1+6*ρ)*Real.exp η+ε)*Real.exp (-(Real.log (1+2*h*t)/2)) := by
  let σ := ε*Real.exp (-degreeGateNormHorizon h)/((Fintype.card T:ℝ)+1)
  have hσ : 0<σ := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  rw [Metric.tendsto_atTop] at hM
  obtain ⟨N,hN⟩ := hM σ hσ
  refine ⟨N,?_⟩
  intro n hn e D hD hm t ht
  let u := Real.log (1+2*h*t)/2
  obtain ⟨hu,hut⟩ := degree_gate_normal_log_clock h t hh ht
  have hρ1 : ρ≤1 := by linarith
  have hSim : ∀ q∈(C.offers e)\D, |C.degGateDepth τ a n e q t-degreeGateNormalHit M h e q u|≤σ := by
    intro q _
    unfold degreeGateNormalHit
    rw [hut,extendMap,clipTime_of_mem ht]
    change |(C.degreeGateDepthMap τ a n ⟨t,ht⟩) (e,q)-M ⟨t,ht⟩ (e,q)|≤σ
    rw [←Real.dist_eq]
    exact (pointwise_dist_le (C.degreeGateDepthMap τ a n) M ⟨t,ht⟩ e q).trans (hN n hn).le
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
  have hLim : (∏ q∈(C.offers e)\D, (1-degreeGateNormalHit M h e q u)) ≤
      ((1+6*ρ)*Real.exp η)*Real.exp (-u) := by
    have H := (abs_le.mp hCal').2
    unfold degreeGateRegularProduct at H
    have hI : (inferInstance : DecidableEq T)=Classical.decEq T := Subsingleton.elim _ _
    rw [←hI] at H
    have hK : 1+2*(D.card:ℝ)*ρ≤1+6*ρ := by nlinarith [mul_le_mul_of_nonneg_right h3 hρ]
    have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.exp_pos η).le)
      (Real.exp_pos (-u)).le
    calc
      _ = ((∏ q∈(C.offers e)\D,(1-degreeGateNormalHit M h e q u))-Real.exp (-u))+Real.exp (-u) := by ring
      _ ≤ (((1+2*(D.card:ℝ)*ρ)*Real.exp η-1)*Real.exp (-u))+Real.exp (-u) := add_le_add_right H _
      _ = (1+2*(D.card:ℝ)*ρ)*Real.exp η * Real.exp (-u) := by ring
      _ ≤ _ := H'
  have hCard : (((C.offers e)\D).card:ℝ)≤Fintype.card T := by exact_mod_cast Finset.card_le_univ _
  have hσup : (((C.offers e)\D).card:ℝ)*σ≤ε*Real.exp (-u) := by
    calc
      _ ≤ ((Fintype.card T:ℝ)+1)*σ := mul_le_mul_of_nonneg_right (by linarith) hσ.le
      _ = ε*Real.exp (-degreeGateNormHorizon h) := by dsimp [σ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu.2)) hε.le
  have hG := (abs_le.mp hG).2
  change (∏ q∈(C.offers e)\D, (1-C.degGateDepth τ a n e q t)) ≤
    ((1+6*ρ)*Real.exp η+ε)*Real.exp (-u)
  rw [add_mul]
  exact (sub_le_iff_le_add.mp hG).trans (by linarith only [hLim,hσup])

end
end JSP960.BookPrivateCavity
