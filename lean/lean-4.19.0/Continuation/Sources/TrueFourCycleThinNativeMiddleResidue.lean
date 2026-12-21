module

public import TrueFourCycleThinAllNativeMiddleClock
public import TrueFourCycleLongInjectiveActualMiddleStep
public import TrueFourCycleIndependentOffPaidSectorStep
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMiddleWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDeepRoot
@[expose] public section

/-! Source only. Original one-orientation middle payments for any
selected set of native atoms, including the non-clean complement. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology ENNReal
noncomputable section

def offThinNativeMiddleSelection (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (Select : DegreeGateHostMarkedObject→Prop) : Finset DegreeGateHostMarkedObject :=
  (degreeGatePhysicalMiddleMarkObjects N d q J G e t).filter Select

private theorem offThinNativeMiddleSelection_all (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer) :
    offThinNativeMiddleSelection N d q J G e t (fun _=>True)=degreeGatePhysicalMiddleMarkObjects N d q J G e t := by
  ext z
  simp only [offThinNativeMiddleSelection,Finset.mem_filter,and_true]

def offThinPhysicalMiddleDial (N d q J : ℕ) (G : Graph)
    (Select : DegreeGateHostMarkedObject→Prop) (K : Edge→ℝ) (b : ℝ) : ℝ :=
  let A := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let T := liveProposals (physicalCompleteOffers N) G
  (∑ e∈A,∑ t∈T,K e*(2*∑ z∈offThinNativeMiddleSelection N d q J G e t Select,
    degreeGateNativeMarkedCoefficient N d G 1 b z))/(T.card:ℝ)

def offThinAlreadyPaidMiddle (N d : ℕ) (G : Graph)
    (S : DegreeGateHostMarkedObject→Prop) (z : DegreeGateHostMarkedObject) : Prop :=
  S z ∧ OffNativeRawAtomClean (liveProposals (physicalCompleteOffers N) G) d z ∧
    DegreeGateSharedIndex z.2.1.1 z.2.1.2 0

theorem off_thin_native_middle_selected_disjoint_cover
    (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (Select : DegreeGateHostMarkedObject→Prop) :
    let A := degreeGatePhysicalMiddleMarkObjects N d q J G e t
    let P := offThinNativeMiddleSelection N d q J G e t Select
    let R := offThinNativeMiddleSelection N d q J G e t (fun z=>¬Select z)
    Disjoint P R ∧ P∪R=A := by
  intro A P R
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro z hz hR
    simp only [P,R,offThinNativeMiddleSelection,Finset.mem_filter] at hz hR
    exact hR.2 hz.2
  · ext z
    rw [Finset.mem_union]
    simp only [P,R,A,offThinNativeMiddleSelection,Finset.mem_filter]
    by_cases H : Select z <;> simp [H]

theorem off_thin_native_middle_disjoint_retained (N d q J : ℕ) (G : Graph) (e : Edge)
    (t : Offer) (Select : DegreeGateHostMarkedObject→Prop) (R : Finset DegreeGateHostMarkedObject)
    (hR : ∀ z∈R,degreeGateNativePositiveCount N d G z≤J) :
    Disjoint R (offThinNativeMiddleSelection N d q J G e t Select) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hm
  have hMid : DegreeGateMiddleMark N d q J G z :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  exact (not_lt_of_ge (hR z hz)) hMid.1

theorem off_thin_native_middle_excludes_deep (N d q J : ℕ) (G : Graph) (e : Edge)
    (t : Offer) (Select : DegreeGateHostMarkedObject→Prop) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinNativeMiddleSelection N d q J G e t Select) : ¬DegreeGateDeepMark d q z := by
  have hMid : DegreeGateMiddleMark N d q J G z :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  obtain ⟨_,hL,hR⟩ := hMid
  unfold DegreeGateDeepMark
  omega

theorem off_thin_native_middle_clean_selection_readout
    (N d q J : ℕ) (G : Graph) (e : Edge) (S : DegreeGateHostMarkedObject→Prop)
    (F : DegreeGateHostMarkedObject→ℝ) :
    (∑ z∈longInjectiveMiddleSelectedAt N d q J G e S,F z)=
      ∑ t∈liveProposals (physicalCompleteOffers N) G,
        ∑ z∈offThinNativeMiddleSelection N d q J G e t (offThinAlreadyPaidMiddle N d G S),F z := by
  let T := liveProposals (physicalCompleteOffers N) G
  let A (t : Offer) := offThinNativeMiddleSelection N d q J G e t (offThinAlreadyPaidMiddle N d G S)
  have hSet : longInjectiveMiddleSelectedAt N d q J G e S=T.biUnion A := by
    ext z
    unfold longInjectiveMiddleSelectedAt A offThinNativeMiddleSelection
    simp only [Finset.mem_biUnion,Finset.mem_filter,offThinAlreadyPaidMiddle,T]
    constructor
    · rintro ⟨⟨t,ht,hz⟩,hP⟩
      exact ⟨t,ht,hz,hP⟩
    · rintro ⟨t,ht,hz,hP⟩
      exact ⟨⟨t,ht,hz⟩,hP⟩
  rw [hSet,Finset.sum_biUnion]
  intro t _ u _ hNe
  refine Finset.disjoint_left.mpr ?_
  intro z ht hu
  have hT := (degree_gate_middle_object_keys N d q J G e t z (Finset.mem_filter.mp ht).1).2
  have hU := (degree_gate_middle_object_keys N d q J G e u z (Finset.mem_filter.mp hu).1).2
  exact hNe (hT.symm.trans hU)

theorem off_thin_middle_clean_dial_eq_archived
    (N d q J : ℕ) (G : Graph) (S : DegreeGateHostMarkedObject→Prop)
    (K : Edge→ℝ) (b : ℝ) :
    offThinPhysicalMiddleDial N d q J G (offThinAlreadyPaidMiddle N d G S) K b=
      longInjectiveActualMiddleScore N d q J G S K b := by
  unfold offThinPhysicalMiddleDial longInjectiveActualMiddleScore
  apply congrArg (fun x : ℝ=>x/((liveProposals (physicalCompleteOffers N) G).card:ℝ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [off_thin_native_middle_clean_selection_readout N d q J G e S]
  simp only [←Finset.mul_sum]
  ring

/-- Pay the residue of precisely the clean positive history selector
the archived middle proof has used, with the original one-orientation factor. -/
theorem off_thin_middle_dial_split_archived_and_residue
    (N d q J : ℕ) (G : Graph) (S : DegreeGateHostMarkedObject→Prop)
    (K : Edge→ℝ) (b : ℝ) :
    offThinPhysicalMiddleDial N d q J G (fun _=>True) K b=
      longInjectiveActualMiddleScore N d q J G S K b+
        offThinPhysicalMiddleDial N d q J G (fun z=>¬offThinAlreadyPaidMiddle N d G S z) K b := by
  rw [←off_thin_middle_clean_dial_eq_archived]
  unfold offThinPhysicalMiddleDial
  rw [←add_div]
  apply congrArg (fun x : ℝ=>x/((liveProposals (physicalCompleteOffers N) G).card:ℝ))
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨hDis,hEq⟩ := off_thin_native_middle_selected_disjoint_cover N d q J G e t
    (offThinAlreadyPaidMiddle N d G S)
  rw [←mul_add,←mul_add,←Finset.sum_union hDis,hEq]
  simp only [offThinNativeMiddleSelection_all]

theorem off_thin_physical_middle_dial_eq_native_curvature
    (N d q J : ℕ) (G : Graph) (K : Edge→ℝ) (b : ℝ) :
    offThinPhysicalMiddleDial N d q J G (fun _=>True) K b=
      (∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
        ∑ t∈liveProposals (physicalCompleteOffers N) G,
          K e*degreeGateNativeCurvMiddle N d q J G e t 1 b)/
            ((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  simp only [offThinPhysicalMiddleDial,offThinNativeMiddleSelection_all,degreeGateNativeCurvMiddle]

private theorem off_thin_physical_middle_atomic_mass (N d q J : ℕ) (G : Graph) (b : ℝ) :
    (∑ z∈degreeGatePhysicalMarkedMiddle N d q J G,|degreeGateNativeMarkedCoefficient N d G 1 b z|)≤
      degreeGateNativeLongMiddleAbs N d q J G 1 b := by
  let F := fun z=>|degreeGateNativeMarkedCoefficient N d G 1 b z|
  refine (sum_le_sum_of_subset_of_nonneg (degree_gate_physical_mark_middle_subset N d q J G)
    (fun z _ _=>abs_nonneg _)).trans ?_
  unfold degreeGatePhysicalNativeMiddle degreeGateNativeLongMiddleAbs
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro m _
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro k _
  refine (degree_gate_sum_biUnion_bound _ _ _ (fun _=>abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro l _
  unfold degreeGateMiddleSector degreeGateNativeSectorAbs
  split_ifs <;> simp only [sum_empty,le_refl,F]

theorem off_thin_physical_middle_any_selection_rate
    (N d q L : ℕ) (G : Graph) (h : ℝ) (hn : 3≤N)
    (hh : 1≤h) (hhN : h≤(N:ℝ)) (hL : (L:ℝ)≤3*h)
    (dial : ℝ≥0∞) [Fact (dial≤1)]
    (hCal : DegreeGatePhysicalRowCal N q G dial h 2)
    (hRows : ∀ x y,((liveProposals (physicalCompleteOffers N) G).filter
      fun t=>canonicalEdge x y∈t.edges).card≤L)
    (K : Edge→ℝ)
    (hGrad : ∀ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),|K e|≤(N:ℝ))
    (hLive : (liveProposals (physicalCompleteOffers N) G).Nonempty)
    (Select : DegreeGateHostMarkedObject→Prop) :
    |offThinPhysicalMiddleDial N d q (longInjectiveMiddleLogCut N 10) G Select K dial.toReal|≤
      96*(N:ℝ)^(-6:ℝ) := by
  let X := (N:ℝ)
  let J := longInjectiveMiddleLogCut N 10
  let Q := degreeGateModelQ h 1
  let S := degreeGateNormHorizon h
  let A := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let T := liveProposals (physicalCompleteOffers N) G
  let F (z : DegreeGateHostMarkedObject) := degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z
  let M (e : Edge) (t : Offer) := 2*∑ z∈offThinNativeMiddleSelection N d q J G e t Select,F z
  let C := degreeGateNativeLongMiddleAbs N d q J G 1 dial.toReal
  have hx : 0<X := by unfold X; exact_mod_cast (show 0<N by omega)
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh0).le
  have hQ0 : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hQ1 : Q≤1 := by
    unfold Q degreeGateModelQ
    apply Real.exp_le_one_iff.mpr
    have H := Real.log_nonneg (show 1≤1+2*h*1 by nlinarith)
    linarith
  have hTilt : (1/2:ℝ)^J*Real.exp (96*S)≤X^(-10:ℝ) := by
    have hExp : 3≤Real.exp 2 := by
      linarith only [Real.add_one_le_exp (2:ℝ)]
    have hLo : 96≤36*Real.exp 2 := by linarith only [hExp]
    have hMono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hLo hS)
    exact (mul_le_mul_of_nonneg_left hMono (by positivity)).trans
      (longInjective_middle_log_tail_numeric N hn h 10 hh hhN)
  have hSize : 16*Q*X^2*(L:ℝ)≤48*X^3 := by
    have hL' : (L:ℝ)≤3*X := hL.trans (by linarith only [hhN])
    calc
      _ ≤ 16*1*X^2*(3*X) := by gcongr
      _ = _ := by ring
  have hC : C≤(48*X^3)*X^(-10:ℝ) := by
    have H := degree_gate_all_native_long_middle_abs_coarse N d q J L G 1 h dial
      (by norm_num) hh0 hL hCal hRows
    refine H.trans ?_
    rw [mul_assoc (16*Q*X^2*(L:ℝ))]
    exact mul_le_mul hSize hTilt (by positivity) (by positivity)
  have hM : (∑ e∈A,∑ t∈T,|M e t|)≤2*C := by
    refine le_trans (b:=2*∑ z∈degreeGatePhysicalMarkedMiddle N d q J G,|F z|) ?_ ?_
    · rw [degree_gate_sum_physical_mark_middle,Finset.mul_sum]
      apply sum_le_sum
      intro e _
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro t _
      unfold M
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>abs_nonneg _)))
        (by norm_num)
    · exact mul_le_mul_of_nonneg_left (off_thin_physical_middle_atomic_mass N d q J G dial.toReal)
        (by norm_num)
  have hP := off_paid_sector_gradient_pairing A T K (fun t e=>M e t) X (2*C) hx.le hGrad (by
    rw [Finset.sum_comm]
    exact hM)
  have hOne : (1:ℝ)≤T.card := by exact_mod_cast hLive.card_pos
  unfold offThinPhysicalMiddleDial
  change |(∑ e∈A,∑ t∈T,K e*M e t)/(T.card:ℝ)|≤_
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hOne),Finset.sum_comm]
  refine (div_le_self (abs_nonneg _) hOne).trans (hP.trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2))
    hx.le).trans_eq ?_
  calc
    _ = 96*(X^4*X^(-10:ℝ)) := by ring
    _ = _ := by rw [←Real.rpow_natCast X 4,←Real.rpow_add hx]; norm_num [X]

#print axioms off_thin_native_middle_selected_disjoint_cover
#print axioms off_thin_physical_middle_any_selection_rate
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
