module

public import TrueFourCycleThinSymmetricSectorScore
public import TrueFourCycleIndependentOffNativeNestedBothActualTail
public import TrueFourCycleIndependentOffShortGuardedDialFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinNestedLeftBank (N d J : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  (range (J+1)).biUnion (fun r=>(range r).biUnion (fun l=>offNativeNestedLeftRoster N d l r l G))

def offThinNestedBank (N d J : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  let A := offThinNestedLeftBank N d J G
  A∪A.map offNativeSwapMarks.toEmbedding

def offThinNestedSignedScore (N d J : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (z∈offThinNestedBank N d J G)) true

private theorem off_thin_nested_left_admit (N d J : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject) (hz : z∈offThinNestedLeftBank N d J G) :
    ∃ l r k,z∈degreeGateNativeMarkedSector N d l r k G := by
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hr
  exact ⟨l,r,l,(Finset.mem_filter.mp hl).1⟩

theorem off_thin_nested_signed_score_eq (N d J : ℕ) (G : Graph) (base : Offer) :
    offThinNestedSignedScore N d J G base=
      ∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N d G
        (offThinNestedLeftBank N d J G) (offShortReleaseActualGradient N base G) b := by
  let A := offThinNestedLeftBank N d J G
  have hLen (z : DegreeGateHostMarkedObject) (hz : z∈A) : z.2.1.1.length<z.2.1.2.length := by
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨_,f,R,hWords⟩ := Finset.mem_filter.mp hl
    rw [hWords]
    simp
  have hSwap (z : DegreeGateHostMarkedObject) : offNativeSwapMarks (offNativeSwapMarks z)=z := by
    rcases z with ⟨e,⟨W,V⟩,τ⟩
    rfl
  have hDis : Disjoint A (A.map offNativeSwapMarks.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz'
    have h₁ := hLen u hu
    have h₂ : u.2.1.2.length<u.2.1.1.length := hLen (offNativeSwapMarks u) hz
    omega
  unfold offThinNestedSignedScore
  rw [off_thin_original_symmetric_sector_score N d G base (offThinNestedBank N d J G)]
  · apply intervalIntegral.integral_congr
    intro b _
    let f (z : DegreeGateHostMarkedObject) := offShortReleaseActualGradient N base G z.1*
      degreeGateNativeMarkedCoefficient N d G 1 b z
    unfold offNativeRetainedDialScore
    change (1-b)*((∑ z∈A∪A.map offNativeSwapMarks.toEmbedding,f z)/_)=
      (1-b)*(2*(∑ z∈A,f z)/_)
    rw [Finset.sum_union hDis,Finset.sum_map]
    have hEq : ∑ z∈A,f (offNativeSwapMarks.toEmbedding z)=∑ z∈A,f z := by
      exact Finset.sum_congr rfl (fun z _=>by
        unfold f
        simp only [Equiv.toEmbedding_apply,off_native_marked_coefficient_swap]
        rfl)
    rw [hEq,two_mul]
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact off_thin_nested_left_admit N d J G z h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨l,r,k,h⟩ := off_thin_nested_left_admit N d J G u hu
      exact ⟨r,l,k,off_native_swap_cell_mem N d l r k G u h⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨z,h,rfl⟩)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_union_left _ ((hSwap u).symm ▸ hu)

theorem off_thin_native_log_cut_le_old (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,longInjectiveMiddleLogCut N 10≤offShortReleaseCutoff L N := by
  let K := (36*Real.exp 2+10)/Real.log 2
  have hLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  filter_upwards [hLog.eventually_ge_atTop (max K 0)] with N hN
  change max K 0 ≤ Real.log (N:ℝ) at hN
  have hP : K*Real.log (N:ℝ)≤(Real.log (N:ℝ))^2 := by
    exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hN)
      ((le_max_right _ _).trans hN)).trans_eq (by ring)
  exact (Nat.ceil_mono hP).trans (Nat.le_add_left _ _)

theorem off_thin_guard_restrict_nonnegative (T : Finset Offer)
    (A B : ℕ→Graph→Prop) (f : Graph→ℝ) (hf : ∀ G,0≤f G)
    (hAB : ∀ i G,A i G→B i G) (k i : ℕ) (G : Graph) :
    guardedHostMean T A f k i G≤guardedHostMean T B f k i G := by
  have hPos : ∀ k i G,0≤guardedHostMean T B f k i G := by
    intro k
    induction k with
    | zero => intro i G; unfold guardedHostMean; split; exact hf G; exact le_rfl
    | succ k ih =>
      intro i G
      unfold guardedHostMean
      split
      · exact div_nonneg (Finset.sum_nonneg (fun t _=>ih _ _)) (Nat.cast_nonneg _)
      · exact le_rfl
  induction k generalizing i G with
  | zero =>
    by_cases h : A i G
    · simp [guardedHostMean,h,hAB _ _ h]
    · simpa only [guardedHostMean,ite_eq_right h] using hPos 0 i G
  | succ k ih =>
    by_cases h : A i G
    · simp only [guardedHostMean,ite_eq_left h,ite_eq_left (hAB _ _ h)]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _=>ih _ _)) (Nat.cast_nonneg _)
    · simpa only [guardedHostMean,ite_eq_right h] using hPos (k+1) i G

def offThinNestedBill (L N i : ℕ) : ℝ :=
  (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*offNativeNestedLeftStoppedWidth L N i

/-- Guarded annealed absolute debit for the first actual remainder
owner, at every common depth above the archived atom-width threshold.
The smaller retained cutoff is imposed before the signed integral. -/
theorem off_thin_native_nested_abs_annealed (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i (fun G=>
        |offThinNestedSignedScore N d (longInjectiveMiddleLogCut N 10) G base|)≤offThinNestedBill L N i := by
  filter_upwards [off_native_nested_left_actual_stopped_all L base,
    off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
    off_short_release_actual_harmonic_grid,off_thin_native_log_cut_le_old L,
    eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hCut hN
  intro i hi
  obtain ⟨D,hD⟩ := hMom i hi.le
  let J := longInjectiveMiddleLogCut N 10
  let Jbig := offShortReleaseCutoff L N
  let C := offShortReleaseGradientBound N i
  let M := offShortReleaseLiveFloor N i
  let T := physicalCompleteOffers N
  let H := offShortReleaseGood N
  let H' := offLongRootJointGuard r N
  have hc : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
  have hp : 0<wheelCutDensity N (lowerCommonM₀ N) i := by
    have hi' : i≤actualCut offDeepEta N := by
      rw [show offDeepEta=sharedCutEta by norm_num [offDeepEta,sharedCutEta] ]
      exact hi.le
    have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
  have hm : 0<M := by
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm' : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hGrid.1,hiR]
    change 0<(lowerCommonM₀ N-3*(i:ℝ))*wheelCutDensity N (lowerCommonM₀ N) i/6
    positivity
  refine ⟨D+Jbig+1,?_⟩
  intro d hd
  let F (G : Graph) (b : ℝ) := offNativeRetainedDialScore N d G (offThinNestedLeftBank N d J G)
    (offShortReleaseActualGradient N base G) b
  let U (b : ℝ) (G : Graph) := ∑ r∈range (Jbig+1),∑ l∈range r,
    ∑ z∈offNativeNestedLeftRoster N d l r l G,|degreeGateNativeMarkedCoefficient N d G 1 b z|
  simp_rw [off_thin_nested_signed_score_eq]
  change guardedHostMean T H' (fun G=>|∫ b in (0:ℝ)..1,(1-b)*F G b|) i 0 (physicalCompleteGraph N)≤_
  apply off_native_guarded_integrated_cost_bound T H' F
    (fun G=>by
      unfold F offNativeRetainedDialScore
      simp only [mul_div_assoc]
      exact continuous_const.mul (off_native_retained_signed_dial_continuous N d G (offThinNestedLeftBank N d J G)
          (offShortReleaseActualGradient N base G) 1)) i 0 (physicalCompleteGraph N)
  intro b hb
  have hWidth : guardedHostMean T H' (U b) i 0 (physicalCompleteGraph N)≤
      offNativeNestedLeftStoppedWidth L N i :=
    (off_thin_guard_restrict_nonnegative T H' H (U b)
      (fun G=>by unfold U; positivity) (fun _ _ h=>h.1) _ _ _).trans (hD d hd b hb)
  refine (off_fresh_short_guarded_host_mono_at_terminal T H' _ (fun G=>(2*C/M)*U b G)
    0 i (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    rw [zero_add] at hg
    let A := offThinNestedLeftBank N d J G
    have hGood : offShortReleaseGood N i G := hg.1
    have hRoot (z : DegreeGateHostMarkedObject) (hz : z∈A) : z.1∈G.toFinset := by
      obtain ⟨l,r,k,hh⟩ := off_thin_nested_left_admit N d J G z hz
      exact (off_thin_native_cell_live_keys N d l r k G z hh).1
    have hRow := off_short_native_signed_row_gradient N d G A G.toFinset
      (offShortReleaseActualGradient N base G) b C M hc hm
      (hLive i G hGood.1) hRoot (fun e _=>hGrad i G hGood.1 base e)
    refine hRow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    let a (z : DegreeGateHostMarkedObject) := |degreeGateNativeMarkedCoefficient N d G 1 b z|
    calc
      _ ≤ ∑ e∈G.toFinset,∑ z∈A.filter (fun z=>z.1=e),a z :=
        Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ z∈A,a z := Finset.sum_fiberwise_of_maps_to hRoot a
      _ ≤ ∑ r∈range (J+1),∑ l∈range r,∑ z∈offNativeNestedLeftRoster N d l r l G,a z := by
        refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
        exact Finset.sum_le_sum (fun _ _=>degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _))
      _ ≤ U b G := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hx) (Nat.succ_le_succ hCut))
        · intros
          positivity
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hWidth (by positivity)


/-- The same accepted harmonic bill is summable on the smaller thin
band, with the absolute value applied at each stopped host. -/
theorem off_thin_native_nested_abs_bill_vanishes (r L : ℕ) (base : Offer) :
    Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,offThinNestedBill L N i)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (off_native_nested_left_actual_harmonic L)
  · filter_upwards [off_thin_native_nested_abs_annealed r L base] with N hN
    apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨D,hD⟩ := hN i ((mem_Ico.mp hi).2)
    have H := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N)
      (offLongRootJointGuard r N) (fun _=>0)
      (fun G=>|offThinNestedSignedScore N D (longInjectiveMiddleLogCut N 10) G base|) i 0
      (physicalCompleteGraph N) (fun G _=>abs_nonneg _)
    rw [ordinary_guarded_zero_score] at H
    exact H.trans (hD D le_rfl)
  · filter_upwards [off_thin_native_nested_abs_annealed r L base] with N hN
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    · intro i hi _
      obtain ⟨D,hD⟩ := hN i (mem_range.mp hi)
      have H := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N)
        (offLongRootJointGuard r N) (fun _=>0)
        (fun G=>|offThinNestedSignedScore N D (longInjectiveMiddleLogCut N 10) G base|) i 0
        (physicalCompleteGraph N) (fun G _=>abs_nonneg _)
      rw [ordinary_guarded_zero_score] at H
      exact H.trans (hD D le_rfl)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
