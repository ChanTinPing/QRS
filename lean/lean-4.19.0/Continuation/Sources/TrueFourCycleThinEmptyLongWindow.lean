module

public import TrueFourCycleThinOriginalBankScore
public import TrueFourCycleLongInjectiveFullZeroEmptyCells
public import TrueFourCycleIndependentOffNativeTrueLongRootForkAnnealed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators Topology Interval
noncomputable section

private theorem off_thin_full_zero_lift_swap {T : Finset Offer} {d : ℕ} {base : Offer}
    {z : DegreeGateHostMarkedObject} (A : OffNativeOrderedMarkLift T d base z)
    (B : OffNativeOrderedMarkLift T d base (offNativeSwapMarks z)) :
    let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    offShortFormalPairSupport C hs B.t B.u B.ht B.hu=
      offShortFormalPairSupport C hs A.t A.u A.ht A.hu := by
  intro C hs
  rcases A with ⟨t,u,ht,hu,hNe,hL,hR⟩
  rcases B with ⟨t',u',ht',hu',hNe',hL',hR'⟩
  have htEq : t'=u := degree_gate_offer_address_injective C hs t' u ht' hu (hL'.trans hR.symm)
  have huEq : u'=t := degree_gate_offer_address_injective C hs u' t hu' ht (hR'.trans hL.symm)
  subst t'
  subst u'
  simp only [offShortFormalPairSupport]
  rw [Finset.union_comm]

/-- Both formal path footprints use the same full-union injectivity
test when the two typed lifts are exchanged. -/
theorem off_thin_empty_root_fork_swap (N d L l r : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈offShortTrueRootForkRoster N d L l r G base) :
    offNativeSwapMarks z∈offShortTrueRootForkRoster N d L r l G base := by
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  obtain ⟨hl,hr,hNN,hInj⟩ := (mem_filter.mp hw).2
  have hW := off_native_swap_cell_mem N d l r 0 G w.val w.property
  refine mem_map.mpr ⟨⟨offNativeSwapMarks w.val,hW⟩,mem_filter.mpr
    ⟨mem_attach _ _,hr,hl,?_,?_⟩,rfl⟩
  · exact ⟨hNN.2,hNN.1⟩
  · have hEq := off_thin_full_zero_lift_swap
      (offNativeSelectedMarkLift N d l r 0 G base w.val w.property)
      (offNativeSelectedMarkLift N d r l 0 G base (offNativeSwapMarks w.val) hW)
    exact Set.InjOn.mono (Finset.coe_subset.mpr (le_of_eq hEq)) hInj

def offThinNativeFullZeroCellSelection (N d L J : ℕ) (G : Graph) (base : Offer)
    (c : LongInjectiveZeroCell) (z : DegreeGateHostMarkedObject) : Prop :=
  (∃ he : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G),
    z∈longInjectiveZeroCellSet L (longInjectiveOriginalFullZeroBank N d G base z.1 z.2.2 he) c) ∧
    degreeGateNativePositiveCount N d G z≤J

def offThinNativeEmptyLongOrdered (N d L J : ℕ) (G : Graph) (base : Offer) :
    Finset DegreeGateHostMarkedObject :=
  (offNativeRootForkLongLengths J L).biUnion
    (fun p=>offNativeTrueLongRootForkRoster N d L p.1 p.2 G base)

private theorem off_thin_empty_long_ordered_native (N d L l r : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈offNativeTrueLongRootForkRoster N d L l r G base) :
    z∈degreeGateNativeMarkedSector N d l r 0 G := by
  unfold offNativeTrueLongRootForkRoster at hz
  split at hz
  · exact off_short_true_root_fork_roster_native N d (max l r) l r G base hz
  · simp at hz

private theorem off_thin_empty_long_lengths_mem (J L l r : ℕ) :
    (l,r)∈offNativeRootForkLongLengths J L ↔ l+r≤J ∧ (L<l ∨ L<r) := by
  simp only [offNativeRootForkLongLengths,offNativeRootForkTriangle,mem_filter,mem_product,Finset.mem_range]
  omega

private theorem off_thin_empty_long_cell_eq_ordered (N d L J : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinOriginalBank N d G) :
    offThinNativeFullZeroCellSelection N d L J G base .emptyLong z ↔
      z∈offThinNativeEmptyLongOrdered N d L J G base := by
  obtain ⟨he,_,hBank⟩ := (off_thin_original_bank_mem N d G z).mp hz
  have hOccupied := List.mem_toFinset.mp he
  have hE : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset hOccupied),hOccupied⟩
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  have hCell := longInjective_original_empty_long_exact N d L G base z.1 z.2.2 hE z
  constructor
  · rintro ⟨⟨_,hc⟩,hCount⟩
    have hRoster := (hCell.mp hc).2
    have hn := off_thin_empty_long_ordered_native N d L l r G base z hRoster
    have hCard := off_thin_native_cell_positive_count N d l r 0 G z hn
    have hOut : L<l ∨ L<r := by
      by_contra h
      simp [offNativeTrueLongRootForkRoster,h,l,r] at hRoster
    exact mem_biUnion.mpr ⟨(l,r),(off_thin_empty_long_lengths_mem J L l r).mpr
      ⟨by simpa only [hCard,Nat.sub_zero] using hCount,hOut⟩,hRoster⟩
  · intro h
    obtain ⟨⟨a,b⟩,hab,hRoster⟩ := mem_biUnion.mp h
    have hn := off_thin_empty_long_ordered_native N d L a b G base z hRoster
    obtain ⟨_,_,ha,hb,_⟩ := longInjective_native_sector_unpack N d a b 0 G z hn
    subst a
    subst b
    refine ⟨⟨hE,hCell.mpr ⟨hBank,hRoster⟩⟩,?_⟩
    rw [off_thin_native_cell_positive_count N d l r 0 G z hn,Nat.sub_zero]
    exact ((off_thin_empty_long_lengths_mem J L l r).mp hab).1

/-- The archived empty-trunk roster is ordered. The canonical
one-orientation sector therefore equals half that archived score,
with the original physical live denominator and dial. -/
theorem off_thin_native_empty_long_host_readout (N i d L J : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (hi : JSP960.BookSingleSurvival.IntegerCut.actualCut (3/20:ℝ) N≤ i) :
    offThinNativeSignedSector N d G base
        (fun z=>decide (offThinNativeFullZeroCellSelection N d L J G base .emptyLong z)) true =
      ∫ b in (0:ℝ)..1,(1-b)*(offLongRootActualScore L base (fun _ _=>J) (fun _ _=>d) N i G b/2) := by
  let I := offNativeRootForkLongLengths J L
  let R (p : ℕ×ℕ) := offNativeTrueLongRootForkRoster N d L p.1 p.2 G base
  let A := offThinNativeEmptyLongOrdered N d L J G base
  have hSel : (offThinOriginalBank N d G).filter
      (offThinNativeFullZeroCellSelection N d L J G base .emptyLong)=
      (offThinOriginalBank N d G).filter (fun z=>z∈A) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right (fun hz=>off_thin_empty_long_cell_eq_ordered N d L J G base hG z hz)
  have hA (z : DegreeGateHostMarkedObject) (hz : z∈A) :
      ∃ l r k,z∈degreeGateNativeMarkedSector N d l r k G := by
    obtain ⟨⟨l,r⟩,_,hR⟩ := mem_biUnion.mp hz
    exact ⟨l,r,0,off_thin_empty_long_ordered_native N d L l r G base z hR⟩
  have hSwap (z : DegreeGateHostMarkedObject) (hz : z∈A) : offNativeSwapMarks z∈A := by
    obtain ⟨⟨l,r⟩,hp,hR⟩ := mem_biUnion.mp hz
    obtain ⟨hLen,hRect⟩ := (off_thin_empty_long_lengths_mem J L l r).mp hp
    have hRect' : L<r ∨ L<l := hRect.symm
    have hp' := (off_thin_empty_long_lengths_mem J L r l).mpr ⟨by omega,hRect'⟩
    refine mem_biUnion.mpr ⟨(r,l),hp',?_⟩
    change offNativeSwapMarks z∈offNativeTrueLongRootForkRoster N d L r l G base
    rw [offNativeTrueLongRootForkRoster,ite_eq_left hRect] at hR
    rw [offNativeTrueLongRootForkRoster,ite_eq_left hRect']
    unfold offNativeTrueRootForkAnyLength at hR ⊢
    rw [max_comm r l]
    exact off_thin_empty_root_fork_swap N d (max l r) l r G base z hR
  have hDis : (I : Set (ℕ×ℕ)).PairwiseDisjoint R := by
    intro p _ p' _ hNe
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,_,hl,hr,_⟩ := longInjective_native_sector_unpack N d p.1 p.2 0 G z
      (off_thin_empty_long_ordered_native N d L p.1 p.2 G base z hz)
    obtain ⟨_,_,hl',hr',_⟩ := longInjective_native_sector_unpack N d p'.1 p'.2 0 G z
      (off_thin_empty_long_ordered_native N d L p'.1 p'.2 G base z hz')
    exact hNe (Prod.ext (hl.symm.trans hl') (hr.symm.trans hr'))
  calc
    _ = offThinNativeSignedSector N d G base (fun z=>decide (z∈A)) true := by
      rw [off_thin_original_cell_bank_score N d G base
        (offThinNativeFullZeroCellSelection N d L J G base .emptyLong),
        off_thin_original_cell_bank_score N d G base (fun z=>z∈A),hSel]
    _ = _ := by
      rw [off_thin_original_symmetric_sector_score N d G base A hA hSwap]
      apply intervalIntegral.integral_congr
      intro b _
      apply congrArg (fun x : ℝ=>(1-b)*x)
      let f (z : DegreeGateHostMarkedObject) := offShortReleaseActualGradient N base G z.1*
        degreeGateNativeMarkedCoefficient N d G 1 b z
      let T := (liveProposals (physicalCompleteOffers N) G).card
      rw [offLongRootActualScore,ite_eq_left hi]
      have hUnion : (∑ p∈I,∑ z∈R p,f z)=∑ z∈A,f z :=
        (Finset.sum_biUnion hDis).symm
      have hSum : (∑ p∈I,2*(∑ z∈R p,f z)/(T:ℝ))=2*((∑ z∈A,f z)/(T:ℝ)) := by
        rw [←Finset.sum_div,←Finset.mul_sum,hUnion,mul_div_assoc]
      change (∑ z∈A,f z)/(T:ℝ)=(∑ p∈I,2*(∑ z∈R p,f z)/(T:ℝ))/2
      rw [hSum]
      ring

def offThinNativeEmptyLongHost (N d L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide
    (offThinNativeFullZeroCellSelection N d L (longInjectiveMiddleLogCut N 10) G base .emptyLong z)) true

private theorem off_thin_actual_empty_long_host_abs_annealed_nonneg (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i (fun G=>|offThinNativeEmptyLongHost N d L G base|)≤B N i) ∧
      (∀ᶠ N : ℕ in atTop,∀ i∈range (lowerCommonSteps N),0≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈range (lowerCommonSteps N),B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨L₀,hL⟩ := off_long_root_actual_joint_guard_annealed r base
  refine ⟨L₀,?_⟩
  intro L hLarge
  obtain ⟨D,B,hB,hLim⟩ := hL L hLarge
  refine ⟨D,B,?_,?_,hLim⟩
  · filter_upwards [hB] with N hB
    intro i hi d hd
    have hi₁ : JSP960.BookSingleSurvival.IntegerCut.actualCut (3/20:ℝ) N≤ i := (Finset.mem_Ico.mp hi).1
    have hi₂ : i<lowerCommonSteps N := (Finset.mem_Ico.mp hi).2
    unfold ordinaryJointThinChargeMean
    refine le_trans ?_ (hB i hi₂ d hd)
    apply degree_gate_guarded_mean_mono_terminal
    intro G hG
    have hAt : offLongRootJointGuard r N i G := by simpa only [Nat.zero_add] using hG
    unfold offThinNativeEmptyLongHost
    rw [off_thin_native_empty_long_host_readout N i d L (longInjectiveMiddleLogCut N 10) G base hAt.1.2.2 hi₁]
    simp_rw [←mul_div_assoc,intervalIntegral.integral_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_self (abs_nonneg _) (by norm_num)
  · filter_upwards [hB] with N hB
    intro i hi
    let T := physicalCompleteOffers N
    let good := offLongRootJointGuard r N
    let G₀ := physicalCompleteGraph N
    let F (G : Graph) := |∫ a in (0:ℝ)..1,(1-a)*offLongRootActualScore L base
      (fun n _=>longInjectiveMiddleLogCut n 10) (fun _ _=>D N i) N i G a|
    have hZero : guardedHostMean T good (fun _=>(0:ℝ)) i 0 G₀=0 := by
      simpa only [zero_mul] using guardedHostMean_mul T good (fun _=>(0:ℝ)) 0 i 0 G₀
    have hMean : 0≤guardedHostMean T good F i 0 G₀ := by
      rw [←hZero]
      exact degree_gate_guarded_mean_mono_terminal T good _ F i 0 G₀ (fun _ _=>abs_nonneg _)
    exact hMean.trans (hB i (mem_range.mp hi) (D N i) le_rfl)

theorem off_thin_actual_empty_long_host_abs_annealed (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i (fun G=>|offThinNativeEmptyLongHost N d L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈range (lowerCommonSteps N),B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨L₀,hL⟩ := off_thin_actual_empty_long_host_abs_annealed_nonneg r base
  refine ⟨L₀,?_⟩
  intro L hL'
  obtain ⟨D,B,hPay,_,hLim⟩ := hL L hL'
  exact ⟨D,B,hPay,hLim⟩

/-- A nonnegative price on the full accepted grid keeps its normalized
vanishing when the sum is restricted to the exact ordinary thin band. -/
theorem off_thin_retained_window_sum_of_full_grid (B : ℕ→ℕ→ℝ)
    (hB : ∀ᶠ N : ℕ in atTop,∀ i∈range (lowerCommonSteps N),0≤B N i)
    (hFull : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hFull
  · filter_upwards [hB] with N hN
    exact div_nonneg (sum_nonneg fun i hi=>hN i (mem_range.mpr (mem_Ico.mp hi).2)) (by positivity)
  · filter_upwards [hB] with N hN
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_range.mpr (mem_Ico.mp hi).2)
      (fun i hi _=>hN i hi)

theorem off_thin_actual_empty_long_host_abs_annealed_window (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i (fun G=>|offThinNativeEmptyLongHost N d L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨L₀,hL⟩ := off_thin_actual_empty_long_host_abs_annealed_nonneg r base
  refine ⟨L₀,?_⟩
  intro L hL'
  obtain ⟨D,B,hPay,hNN,hLim⟩ := hL L hL'
  exact ⟨D,B,hPay,off_thin_retained_window_sum_of_full_grid B hNN hLim⟩

#print axioms off_thin_empty_root_fork_swap
#print axioms off_thin_native_empty_long_host_readout
#print axioms off_thin_actual_empty_long_host_abs_annealed
#print axioms off_thin_actual_empty_long_host_abs_annealed_window
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
