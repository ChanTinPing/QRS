module

public import TrueFourCycleThinJointPathFromComponents
public import TrueFourCycleThinJointDebitAssembly
public import TrueFourCycleIndependentOffShortSoleAliasActualOldAbsoluteTailAssembler
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

def offThinHostScorePath (F : ℕ→ℕ→Graph→ℝ) (n : ℕ)
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ i∈ordinaryThinBand n,F n i (offTraceHostAt (lowerCommonSteps n) i (physicalCompleteGraph n) w)

/-- Markov on the literal common-prefix law. The accepted prefix
may satisfy a stronger guard than the stopped host calculations. -/
theorem off_thin_joint_path_tail_of_host_means
    (r : ℕ) (F : ℕ→ℕ→Graph→ℝ) (B : ℕ→ℕ→ℝ)
    (hPrice : ∀ᶠ n : ℕ in atTop,∀ i∈ordinaryThinBand n,
      ordinaryJointThinChargeMean r n i (fun G=>|F n i G|)≤B n i)
    (hSum : Tendsto (fun n=>(∑ i∈ordinaryThinBand n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (independentOffPrefixLaw n) (fun w=>decide
      (traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w ∧
        ε*(n:ℝ)^(3/2:ℝ)< |offThinHostScorePath F n w|))) atTop (𝓝 0) := by
  let keep (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    traceGood (offLongRootJointGuard r n) 0 (physicalCompleteGraph n) w
  let f (n i : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    F n i (offTraceHostAt (lowerCommonSteps n) i (physicalCompleteGraph n) w)
  let C (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    ∑ i∈ordinaryThinBand n,if keep n w then |f n i w| else 0
  let b (n : ℕ) := ε*(n:ℝ)^(3/2:ℝ)
  have hC (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : 0≤C n w :=
    sum_nonneg (fun i hi=>by split <;> positivity)
  have hPos : ∀ᶠ n : ℕ in atTop,0<b n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact mul_pos hε (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _)
  have hUpper := hSum.div_const ε
  simp only [zero_div] at hUpper
  have hMean : Tendsto (fun n=>mean (independentOffPrefixLaw n) (C n)/b n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hUpper
    · filter_upwards [hPos] with n hn
      apply div_nonneg _ hn.le
      unfold mean
      exact sum_nonneg (fun w hw=>mul_nonneg ((independentOffPrefixLaw n).weight_nonneg w hw) (hC n w))
    · filter_upwards [hPos,hPrice] with n hn hPay
      have hDen : ((n:ℝ)^(3/2:ℝ))*ε=b n := mul_comm _ _
      rw [div_div,hDen]
      apply div_le_div_of_nonneg_right _ hn.le
      unfold mean C
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i hi
      change mean (independentOffPrefixLaw n) (fun w=>if keep n w then |f n i w| else 0)≤B n i
      have hP := off_native_full_prefix_to_stopped_host (physicalCompleteOffers n) (offLongRootJointGuard r n)
        (fun G=>|F n i G|) (fun G=>abs_nonneg _) i (lowerCommonSteps n) 0
        (physicalCompleteGraph n) (mem_Ico.mp hi).2.le
      exact hP.trans (hPay i hi)
  have hBig := off_signed_stopped_debt_tail (fun n=>independentOffPrefixLaw n) C b hC hPos hMean
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) (Eventually.of_forall (fun n=>?_)) hBig
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((independentOffPrefixLaw n).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · apply prob_mono_on
    intro w _ hw
    have hw' : keep n w ∧ b n< |∑ i∈ordinaryThinBand n,f n i w| := of_decide_eq_true hw
    apply decide_eq_true
    exact (hw'.2.trans_le (Finset.abs_sum_le_sum_abs _ _)).trans_le (by simp [C,hw'.1])

def OffThinJointTail (r : ℕ) (F : ∀ N,PrefixTrace (lowerCommonSteps N)→ℝ) : Prop :=
  ∀ ε : ℝ,0<ε→Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
    (traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w ∧
      ε*(N:ℝ)^(3/2:ℝ)< |F N w|))) atTop (𝓝 0)

theorem off_thin_joint_tail_zero (r : ℕ) : OffThinJointTail r (fun _ _=>0) := by
  intro ε hε
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards with N
  have hNon : 0≤ε*(N:ℝ)^(3/2:ℝ) := by positivity
  simp [prob,bit,not_lt_of_ge hNon]

theorem off_thin_joint_tail_of_eventual_bound (r : ℕ)
    (F : ∀ N,PrefixTrace (lowerCommonSteps N)→ℝ)
    (hF : ∀ ε : ℝ,0<ε→∀ᶠ N : ℕ in atTop,∀ w,
      traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w→
      |F N w|≤ε*(N:ℝ)^(3/2:ℝ)) : OffThinJointTail r F := by
  intro ε hε
  apply (tendsto_const_nhds (x:=0)).congr'
  filter_upwards [hF ε hε] with N h
  symm
  unfold prob
  apply sum_eq_zero
  intro w hw
  have H : ¬(traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w ∧
      ε*(N:ℝ)^(3/2:ℝ)< |F N w|) := fun hw=>(not_lt_of_ge (h w hw.1)) hw.2
  simp [bit,H]

theorem off_thin_choose_bill_depth (r : ℕ)
    (F : ℕ→ℕ→Graph→ℝ) (B : ℕ→ℕ→ℝ)
    (hPrice : ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i (fun G=>|F N d G|)≤B N i)
    (hSum : Tendsto (fun N=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) :
    ∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinJointTail r (offThinHostScorePath (fun n i G=>F n (depth n i) G)) := by
  let Ready (N i D : ℕ) := ∀ d≥D,ordinaryJointThinChargeMean r N i (fun G=>|F N d G|)≤B N i
  let D (N i : ℕ) := if h : ∃ D,Ready N i D then Classical.choose h else 0
  refine ⟨D,?_⟩
  intro depth hDepth ε hε
  apply off_thin_joint_path_tail_of_host_means r _ B _ hSum ε hε
  filter_upwards [hPrice] with N hPrice
  intro i hi
  have hEx : ∃ d,Ready N i d := hPrice i hi
  exact hEx.choose_spec (depth N i) (by simpa only [D,dite_eq_left hEx] using hDepth N i)

theorem off_thin_joint_tail_add_approx (r : ℕ)
    (A B C : ∀ N,PrefixTrace (lowerCommonSteps N)→ℝ)
    (hA : OffThinJointTail r A) (hB : OffThinJointTail r B)
    (hClose : ∀ η : ℝ,0<η→∀ᶠ N : ℕ in atTop,∀ w,
      traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w→
        |C N w-(A N w+B N w)|≤η*(N:ℝ)^(3/2:ℝ)) :
    OffThinJointTail r C := by
  intro ε hε
  let η := ε/3
  have hη : 0<η := by unfold η; positivity
  let keep (N : ℕ) (w : PrefixTrace (lowerCommonSteps N)) :=
    traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w
  let E (F : ∀ N,PrefixTrace (lowerCommonSteps N)→ℝ) (N : ℕ) (w : PrefixTrace (lowerCommonSteps N)) :=
    decide (keep N w ∧ η*(N:ℝ)^(3/2:ℝ)< |F N w|)
  have hSum := (hA η hη).add (hB η hη)
  simp only [add_zero] at hSum
  refine squeeze_zero' (Eventually.of_forall (fun N=>?_)) ?_ hSum
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((independentOffPrefixLaw N).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [hClose η hη] with N hClose
    refine (prob_mono_on (independentOffPrefixLaw N) _ (fun w=>E A N w || E B N w) ?_).trans
      (finite_prob_or_bound _ _ _)
    intro w _ hw
    have hw' : keep N w ∧ ε*(N:ℝ)^(3/2:ℝ)< |C N w| := of_decide_eq_true hw
    have hC := hClose w hw'.1
    have hT := abs_add_le (C N w-(A N w+B N w)) (A N w+B N w)
    rw [sub_add_cancel] at hT
    apply Bool.or_eq_true_iff.mpr
    by_cases h : η*(N:ℝ)^(3/2:ℝ)< |A N w|
    · exact Or.inl (decide_eq_true ⟨hw'.1,h⟩)
    · exact Or.inr (decide_eq_true ⟨hw'.1,by
        have hAB := abs_add_le (A N w) (B N w)
        have hI : ε*(N:ℝ)^(3/2:ℝ)=3*(η*(N:ℝ)^(3/2:ℝ)) := by unfold η; ring
        linarith only [hw'.2,hC,hT,hAB,hI,le_of_not_gt h]⟩)

end
end JSP960.TrueFourCycle
