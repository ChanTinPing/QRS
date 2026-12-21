module

public import TrueFourCycleThinPositiveOldCardSchedule
public import TrueFourCycleIndependentOffShortSoleAliasActualOldRowBind
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinPositiveOldLongScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinPositiveOldSignedScore N d G base (offThinForkLongRetained J L)

def offThinPositiveOldClockCharge (J : ℕ) (h : ℝ) : ℝ :=
  let S := degreeGateNormHorizon h
  (16*((J+2:ℕ):ℝ)/h)*(S*Real.exp (2*S))

/-- Absolute value of the actual signed long old-tip sector at one
host. Positivity of intermediate atom prices permits the coarser
coefficient bound without a signed cancellation for the old marks. -/
theorem off_thin_positive_old_long_host_abs_price
    (N i d J L : ℕ) (G : Graph) (base : Offer)
    (K : ℝ) (hK : 0≤K) (hh : 0<sharedBFLD N i) (hp : 0<sharedBFLp N i) (hN : 0<N) :
    let h := sharedBFLD N i
    let d₀ := (N:ℝ)*sharedBFLp N i
    let Q := degreeGateModelQ h 1
    let M := 24*((J+2:ℕ):ℝ)/d₀
    let R := offThinForkLongRetained J L
    let T := liveProposals (physicalCompleteOffers N) G
    (∀ e∈G.toFinset,|offShortReleaseActualGradient N base G e|≤K) →
    (∀ e∈G.toFinset,∀ w∈R,
      (((offThinPositiveOldCell N d G base w).filter (fun z=>z.1=e)).card:ℝ)≤
        M*h^(offThinForkTotal w+1)*2^w.1) →
    (∀ dial∈Icc (0:ℝ) 1,∀ w∈R,∀ z∈offThinPositiveOldCell N d G base w,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
        (4*Q)*degreeGateForkMass h w.2.1 w.2.2 (w.1+1) 1) →
    |offThinPositiveOldLongScore N d J L G base|≤
      (G.toFinset.card:ℝ)*K*Q*(6*h/d₀)*offThinPositiveOldClockCharge J h/(2*T.card) := by
  intro h d₀ Q M R T hGrad hCount hCoef
  let S := degreeGateNormHorizon h
  let E := G.toFinset
  let A (w : OffThinForkLayout) := offThinPositiveOldCell N d G base w
  let Kroot := 4*Q*M
  let P := (E.card:ℝ)*K*Kroot*(S*Real.exp (2*S))/(T.card:ℝ)
  let F (b : ℝ) := (∑ z∈offThinPositiveOldBank N d G base R,offShortReleaseActualGradient N base G z.1*
    degreeGateNativeMarkedCoefficient N d G 1 b z)/(T.card:ℝ)
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hd₀ : 0<d₀ := mul_pos (by exact_mod_cast hN) hp
  have hM : 0≤M := by unfold M; positivity
  have hKR : 0≤Kroot := by unfold Kroot; positivity
  have hR : R⊆offThinForkTriangle J := fun _ hw=>(Finset.mem_sdiff.mp hw).1
  have hRoots (w : OffThinForkLayout) (z : DegreeGateHostMarkedObject) (hz : z∈A w) : z.1∈E := by
    obtain ⟨hn,_⟩ := (off_thin_positive_old_cell_mem N d G base w z).mp hz
    exact (off_thin_native_cell_live_keys N d _ _ _ G z hn).1
  have hNative (b : ℝ) (hb : b∈Icc (0:ℝ) 1) (w : OffThinForkLayout) (hw : w∈R)
      (e : Edge) (he : e∈E) :
      ∑ z∈(A w).filter (fun z=>z.1=e),|degreeGateNativeMarkedCoefficient N d G 1 b z|≤
        Kroot* |offThinForkLayoutTerm S w| := by
    let C₀ := (A w).filter (fun z=>z.1=e)
    let V := degreeGateForkMass h w.2.1 w.2.2 (w.1+1) 1
    have hV : 0≤V := degree_gate_fork_mass_pos h hh _ _ _
    have hT : |offThinForkLayoutTerm S w|=h^(offThinForkTotal w+1)*2^w.1*V := by
      rw [off_thin_positive_fork_term_native_scale h hh w]
      have hp : 0≤h^(offThinForkTotal w+1)*(2:ℝ)^w.1 := by positivity
      simp only [abs_mul,abs_of_nonneg hp,abs_pow,abs_neg,abs_one,one_pow,mul_one,one_mul,
        abs_of_nonneg hh.le,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg hV,V]
    calc
      _ ≤ ∑ _z∈C₀,(4*Q)*V := Finset.sum_le_sum (fun z hz=>
        hCoef b hb w hw z (Finset.mem_filter.mp hz).1)
      _ = (C₀.card:ℝ)*((4*Q)*V) := by simp [nsmul_eq_mul]
      _ ≤ (M*h^(offThinForkTotal w+1)*2^w.1)*((4*Q)*V) :=
        mul_le_mul_of_nonneg_right (hCount e he w hw) (by positivity)
      _ = _ := by rw [hT]; unfold Kroot; ring
  have hBound (b : ℝ) (hb : b∈Icc (0:ℝ) 1) : |F b|≤P := by
    let c (z : DegreeGateHostMarkedObject) := |degreeGateNativeMarkedCoefficient N d G 1 b z|
    let zPrice (z : DegreeGateHostMarkedObject) := |offShortReleaseActualGradient N base G z.1| *c z
    unfold F P
    rw [abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    refine (degree_gate_sum_biUnion_bound R A zPrice (fun _=>by unfold zPrice c; positivity)).trans ?_
    have hEach (w : OffThinForkLayout) (hw : w∈R) :
        (∑ z∈A w,zPrice z)≤(E.card:ℝ)*K*Kroot* |offThinForkLayoutTerm S w| := by
      rw [←Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1) (hRoots w)]
      have hE (e : Edge) (he : e∈E) :
          (∑ z∈(A w).filter (fun z=>z.1=e),zPrice z)≤K*(Kroot* |offThinForkLayoutTerm S w|) := by
        calc
          _ ≤ ∑ z∈(A w).filter (fun z=>z.1=e),K*c z := by
            apply Finset.sum_le_sum
            intro z hz
            unfold zPrice
            rw [(Finset.mem_filter.mp hz).2]
            exact mul_le_mul_of_nonneg_right (hGrad e he) (abs_nonneg _)
          _ = K*(∑ z∈(A w).filter (fun z=>z.1=e),c z) := by rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hNative b hb w hw e he) hK
      calc
        _ ≤ ∑ _e∈E,K*(Kroot* |offThinForkLayoutTerm S w|) := Finset.sum_le_sum hE
        _ = _ := by simp [nsmul_eq_mul]; ring
    refine (Finset.sum_le_sum hEach).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (off_thin_fork_subset_abs_sum J S hS R hR) (by positivity)
  have hCont : Continuous F := by
    unfold F
    exact (continuous_finset_sum _ (fun z _=>continuous_const.mul
      (longInjective_native_mark_dial_continuous N d G 1 z))).div_const _
  rw [offThinPositiveOldLongScore,off_thin_positive_old_signed_score_exact N d G base R
    (off_thin_fork_long_retained_swap J L)]
  change |∫ b in (0:ℝ)..1,(1-b)*F b|≤_
  refine (off_thin_integrated_signed_abs_half F hCont P hBound).trans_eq ?_
  unfold P Kroot M offThinPositiveOldClockCharge
  rw [div_div,mul_comm (T.card:ℝ) (2:ℝ)]
  congr 1
  field_simp [hh.ne',hd₀.ne']
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
