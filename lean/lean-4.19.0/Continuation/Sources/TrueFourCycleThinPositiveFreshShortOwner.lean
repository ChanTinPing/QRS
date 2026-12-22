module

public import TrueFourCycleThinPositiveFreshShortArchiveBill
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval Topology
noncomputable section

abbrev OffThinFreshArchiveShortLayout (L : ℕ) := (Fin (L+1)×Fin (L+1))×Bool

def offThinFreshArchiveShortBank (N d L : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  (Finset.univ : Finset (OffThinFreshArchiveShortLayout L)).biUnion fun p=>
    offShortFreshActualRoster N d L 0 p.1.1.val p.1.2.val G base p.2

def offThinOriginalPositiveShortFresh (N d J L : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : Prop :=
  offThinOriginalMarkTag N d L G base z=.returnShort ∧ 0<longInjectiveCommonCount z ∧
    z.2.1.1.length+(z.2.1.2.length-longInjectiveCommonCount z)≤J ∧ longInjectiveRawRect L z

def offThinOriginalPositiveShortFreshScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base
    (fun z=>decide (offThinOriginalPositiveShortFresh N d J L G base z)) true

private theorem off_thin_fresh_short_cutoff_congr
    (N d l r k J J' : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hJ : (l-k)+(r-k)<J) (hJ' : (l-k)+(r-k)<J') :
    offNativeSelectedMarkedSector N d l r k J G base ⟨z,hZ⟩=.returnShort ↔
      offNativeSelectedMarkedSector N d l r k J' G base ⟨z,hZ⟩=.returnShort := by
  obtain ⟨_,_,hL,hR,hK⟩ := longInjective_native_sector_unpack N d l r k G z hZ
  let M := offNativeSelectedMarkLift N d l r k G base z hZ
  have hs : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
  have H : longInjectiveCommonCount z=k := longInjective_common_count_unique _ _ hK
  have h₁ := off_thin_native_mark_sector_readout_at M hs J
  have h₂ := off_thin_native_mark_sector_readout_at M hs J'
  dsimp only at h₁ h₂
  change M.sector M.third k J=.returnShort ↔ M.sector M.third k J'=.returnShort
  rw [←H,h₁,h₂,off_first_return_short_iff,off_first_return_short_iff]
  simp only [hL,hR,H,hJ,hJ',and_true]

theorem off_thin_fresh_archive_short_cell_unpack
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (z : DegreeGateHostMarkedObject) (hz : z∈offShortFreshActualRoster N d L 0 a b G base shared) :
    ∃ j : ℕ,∃ hZ : z∈degreeGateNativeMarkedSector N d (j+1+a) (j+1+b) (j+1) G,
      a≤L ∧ b≤L ∧ j+1+a+b≤offShortReleaseCutoff L N ∧
      offNativeSelectedMarkedSector N d (j+1+a) (j+1+b) (j+1) (2*L+1) G base ⟨z,hZ⟩=.returnShort ∧
      decide ((z.2.1.1[j]?).map Prod.snd=(z.2.1.2[j]?).map Prod.snd)=shared := by
  obtain ⟨j,_,hz'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz'
  exact ⟨j,w.property,(Finset.mem_filter.mp hw).2.2⟩

/-- The old signed positive-short estimate owns precisely these
original marks, with the older historical cutoff still explicit. -/
theorem off_thin_fresh_archive_short_original_membership
    (N d L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hNative : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinFreshArchiveShortBank N d L G base ↔
      offThinOriginalPositiveShortFresh N d (offShortReleaseCutoff L N) L G base z := by
  unfold offThinOriginalPositiveShortFresh offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left hNative]
  constructor
  · intro hz
    obtain ⟨⟨⟨a,b⟩,shared⟩,_,hCell⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j,hZ,ha,hb,hC,hTag,_⟩ := off_thin_fresh_archive_short_cell_unpack N d L a.val b.val G base shared z hCell
    obtain ⟨_,_,hL,hR,hK⟩ := longInjective_native_sector_unpack N d _ _ _ G z hZ
    have hCut : longInjectiveCommonCount z=j+1 := longInjective_common_count_unique _ _ hK
    have hA : z.2.1.1.length-longInjectiveCommonCount z=a.val := by rw [hL,hCut]; omega
    have hB : z.2.1.2.length-longInjectiveCommonCount z=b.val := by rw [hR,hCut]; omega
    have hJ : offThinRectangleCutoff L z=a.val+b.val+1 := by
      simp only [offThinRectangleCutoff,hA,hB,ite_eq_left (show a.val≤L ∧ b.val≤L from ⟨ha,hb⟩)]
    refine ⟨?_,by omega,by omega,?_⟩
    · rw [hJ,←off_thin_native_selected_sector_at_coordinates N d _ _ _ _ G base z hZ hNative]
      exact (off_thin_fresh_short_cutoff_congr N d _ _ _ (2*L+1) _ G base z hZ (by omega) (by omega)).mp hTag
    · exact ⟨hA.symm ▸ ha,hB.symm ▸ hb⟩
  · rintro ⟨hTag,hK,hC,hRect⟩
    let n := longInjectiveCommonCount z
    let j := n-1
    let a := z.2.1.1.length-n
    let b := z.2.1.2.length-n
    obtain ⟨hLeft,hRight,_⟩ := longInjective_common_count_spec z.2.1.1 z.2.1.2
    change n≤z.2.1.1.length at hLeft
    change n≤z.2.1.2.length at hRight
    have H : n=j+1 := by unfold j; omega
    have hL : z.2.1.1.length=j+1+a := by unfold a; omega
    have hR : z.2.1.2.length=j+1+b := by unfold b; omega
    have hCut : longInjectiveCommonCount z=j+1 := H
    have hA : a≤L := hRect.1
    have hB : b≤L := hRect.2
    have hC' : j+1+a+b≤offShortReleaseCutoff L N := by change z.2.1.1.length+b≤_ at hC; omega
    have hJ : offThinRectangleCutoff L z=a+b+1 := by
      unfold offThinRectangleCutoff
      exact ite_eq_left ⟨hA,hB⟩
    have hZ : z∈degreeGateNativeMarkedSector N d (j+1+a) (j+1+b) (j+1) G := by simpa only [hL,hR,hCut] using hNative
    have hS : offNativeSelectedMarkedSector N d (j+1+a) (j+1+b) (j+1) (a+b+1) G base ⟨z,hZ⟩=.returnShort := by
      rw [off_thin_native_selected_sector_at_coordinates N d _ _ _ _ G base z hZ hNative,←hJ]
      exact hTag
    have hS' := (off_thin_fresh_short_cutoff_congr N d _ _ _ _ (2*L+1) G base z hZ (by omega) (by omega)).mp hS
    let s := decide ((z.2.1.1[j]?).map Prod.snd=(z.2.1.2[j]?).map Prod.snd)
    refine Finset.mem_biUnion.mpr ⟨((⟨a,by omega⟩,⟨b,by omega⟩),s),Finset.mem_univ _,?_⟩
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.zero_le _,hC'⟩,?_⟩
    exact Finset.mem_map.mpr ⟨⟨z,hZ⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _,Nat.zero_le _,hA,hB,hC',hS',rfl⟩,rfl⟩

private theorem off_thin_fresh_archive_short_cell_disjoint (N d L : ℕ) (G : Graph) (base : Offer) :
    Pairwise (fun p q : OffThinFreshArchiveShortLayout L =>
      Disjoint (offShortFreshActualRoster N d L 0 p.1.1.val p.1.2.val G base p.2)
        (offShortFreshActualRoster N d L 0 q.1.1.val q.1.2.val G base q.2)) := by
  intro p q hpq
  apply Finset.disjoint_left.mpr
  intro z hp hq
  obtain ⟨j,hZ,_,_,_,_,hPS⟩ := off_thin_fresh_archive_short_cell_unpack N d L p.1.1.val p.1.2.val G base p.2 z hp
  obtain ⟨j',hZ',_,_,_,_,hQS⟩ := off_thin_fresh_archive_short_cell_unpack N d L q.1.1.val q.1.2.val G base q.2 z hq
  obtain ⟨_,_,hL,hR,hK⟩ := longInjective_native_sector_unpack N d _ _ _ G z hZ
  obtain ⟨_,_,hL',hR',hK'⟩ := longInjective_native_sector_unpack N d _ _ _ G z hZ'
  have H := longInjective_common_count_unique _ _ hK
  have H' := longInjective_common_count_unique _ _ hK'
  have hEq : j=j' := by omega
  subst j'
  exact hpq (Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (hPS.symm.trans hQS))

private theorem off_thin_fresh_archive_short_swap (N d L : ℕ) (G : Graph) (base : Offer) :
    ∀ z∈offThinFreshArchiveShortBank N d L G base,offNativeSwapMarks z∈offThinFreshArchiveShortBank N d L G base := by
  intro z hz
  obtain ⟨⟨⟨a,b⟩,shared⟩,_,hCell⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨j,hZ,ha,hb,hJ,hTag,hKey⟩ := off_thin_fresh_archive_short_cell_unpack N d L a.val b.val G base shared z hCell
  have hZ' := off_native_swap_cell_mem N d _ _ _ G z hZ
  have hTag' := (off_thin_native_selected_equal_focus_reverse N d _ _ _ (2*L+1) G base z hZ
    (Or.inr (Or.inl hTag))).trans hTag
  have hKey' : decide (((offNativeSwapMarks z).2.1.1[j]?).map Prod.snd=
      ((offNativeSwapMarks z).2.1.2[j]?).map Prod.snd)=shared := by
    change decide ((z.2.1.2[j]?).map Prod.snd=(z.2.1.1[j]?).map Prod.snd)=shared
    have hSwap :
        ((z.2.1.2[j]?).map Prod.snd=(z.2.1.1[j]?).map Prod.snd) ↔
          ((z.2.1.1[j]?).map Prod.snd=(z.2.1.2[j]?).map Prod.snd) := eq_comm
    simpa only [hSwap] using hKey
  have hSwapJ : j+1+b.val+a.val≤offShortReleaseCutoff L N := by omega
  refine Finset.mem_biUnion.mpr ⟨((b,a),shared),Finset.mem_univ _,?_⟩
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.zero_le _,hSwapJ⟩,?_⟩
  exact Finset.mem_map.mpr ⟨⟨offNativeSwapMarks z,hZ'⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_attach _ _,Nat.zero_le _,hb,ha,hSwapJ,hTag',hKey'⟩,rfl⟩

theorem off_thin_fresh_archive_short_score_sum (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinOriginalPositiveShortFreshScore N d (offShortReleaseCutoff L N) L G base=
      (1/2:ℝ)*∑ p : OffThinFreshArchiveShortLayout L,
        offThinFreshArchiveCellScore N d L p.1.1.val p.1.2.val G base p.2 := by
  let A (p : OffThinFreshArchiveShortLayout L) := offShortFreshActualRoster N d L 0 p.1.1.val p.1.2.val G base p.2
  let B := offThinFreshArchiveShortBank N d L G base
  let S (p : OffThinFreshArchiveShortLayout L) (b : ℝ) := offNativeRetainedDialScore N d G (A p)
    (offShortReleaseActualGradient N base G) b
  have hBank (e : Edge) (he : e∈G.toFinset) (τ : Offer) :
      (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>decide (z∈B)=true)=
      (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>decide
        (offThinOriginalPositiveShortFresh N d (offShortReleaseCutoff L N) L G base z)=true) := by
    ext z
    by_cases hz : z∈longInjectiveOriginalRootMarkBank N d G e τ
    · have hFull := longInjective_original_root_mark_native_sector N d G e τ
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),
          List.mem_toFinset.mp he⟩) z hz
      simp only [Finset.mem_filter,hz,true_and,decide_eq_true_eq]
      exact off_thin_fresh_archive_short_original_membership N d L G base z hFull
    · simp [hz]
  have hEq : offThinOriginalPositiveShortFreshScore N d (offShortReleaseCutoff L N) L G base=
      offThinNativeSignedSector N d G base (fun z=>decide (z∈B)) true := by
    dsimp only [offThinOriginalPositiveShortFreshScore,offThinNativeSignedSector]
    apply congrArg (fun u : ℝ => u / ((liveProposals (physicalCompleteOffers N) G).card:ℝ))
    apply Finset.sum_congr rfl
    intro e he
    apply congrArg (fun u : ℝ => offShortReleaseActualGradient N base G e*u)
    apply Finset.sum_congr rfl
    intro τ _
    apply congrArg (fun Q : Finset DegreeGateHostMarkedObject =>
      ∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈Q,degreeGateNativeMarkedCoefficient N d G 1 b z))
    ext z
    simpa only [Finset.mem_filter,decide_eq_true_eq,B] using (Finset.ext_iff.mp (hBank e he τ).symm z)
  have hNative (z : DegreeGateHostMarkedObject) (hz : z∈B) :
      ∃ l r k,z∈degreeGateNativeMarkedSector N d l r k G := by
    obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j,hZ,_⟩ := off_thin_fresh_archive_short_cell_unpack N d L p.1.1.val p.1.2.val G base p.2 z h
    exact ⟨_,_,_,hZ⟩
  rw [hEq,off_thin_original_symmetric_sector_score N d G base B hNative
    (off_thin_fresh_archive_short_swap N d L G base)]
  have hCont (p : OffThinFreshArchiveShortLayout L) :
      Continuous (fun b : ℝ=>(1-b)*S p b) := by
    apply (continuous_const.sub continuous_id).mul
    unfold S offNativeRetainedDialScore
    simp only [mul_div_assoc]
    exact continuous_const.mul (off_native_retained_signed_dial_continuous N d G (A p) (offShortReleaseActualGradient N base G) 1)
  simp only [offThinFreshArchiveCellScore]
  change _=(1/2:ℝ)*∑ p : OffThinFreshArchiveShortLayout L,∫ b in (0:ℝ)..1,(1-b)*S p b
  rw [←intervalIntegral.integral_finsetSum (fun p _=>(hCont p).intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro b _
  let C (z : DegreeGateHostMarkedObject) :=
    offShortReleaseActualGradient N base G z.1*degreeGateNativeMarkedCoefficient N d G 1 b z
  let M := ((liveProposals (physicalCompleteOffers N) G).card:ℝ)
  change (1-b)*((∑ z∈(Finset.univ : Finset (OffThinFreshArchiveShortLayout L)).biUnion A,C z)/M)=
    (1/2:ℝ)*∑ p : OffThinFreshArchiveShortLayout L,(1-b)*(2*(∑ z∈A p,C z)/M)
  have hSum : (∑ z∈(Finset.univ : Finset (OffThinFreshArchiveShortLayout L)).biUnion A,C z)=
      ∑ p : OffThinFreshArchiveShortLayout L,∑ z∈A p,C z :=
    Finset.sum_biUnion (fun u _ v _ huv=>off_thin_fresh_archive_short_cell_disjoint N d L G base huv)
  rw [hSum,←Finset.mul_sum,←Finset.sum_div,←Finset.mul_sum]
  ring

def offThinFreshArchiveShortBill (L N i : ℕ) : ℝ :=
  (1/2:ℝ)*∑ p : OffThinFreshArchiveShortLayout L,offThinFreshArchiveCellBill L p.1.1.val p.1.2.val N i

/-- The historical positive-short original score has an all-depth
annealed absolute bill. Its signed aperture is kept at J_old here. -/
theorem off_thin_original_positive_short_fresh_archive_abs_annealed (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i (fun G=>
          |offThinOriginalPositiveShortFreshScore N d (offShortReleaseCutoff L N) L G base|)≤
            offThinFreshArchiveShortBill L N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,offThinFreshArchiveShortBill L N i)/
        (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let ready (N i D : ℕ) := ∀ (p : OffThinFreshArchiveShortLayout L) (d : ℕ),d≥D→
    ordinaryJointThinChargeMean r N i (fun G=>
      |offThinFreshArchiveCellScore N d L p.1.1.val p.1.2.val G base p.2|)≤
      offThinFreshArchiveCellBill L p.1.1.val p.1.2.val N i
  have hReady : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∃ D,ready N i D := by
    filter_upwards [Filter.eventually_all.mpr (fun p : OffThinFreshArchiveShortLayout L=>
      off_thin_positive_fresh_archive_abs_annealed r L p.1.1.val p.1.2.val (by have := p.1.1.isLt; omega)
        (by have := p.1.2.isLt; omega) base)] with N hN
    intro i hi
    let D (p : OffThinFreshArchiveShortLayout L) := (hN p i hi).choose
    refine ⟨Finset.univ.sup D,?_⟩
    intro p d hd
    exact (hN p i hi).choose_spec d ((Finset.le_sup (Finset.mem_univ p)).trans hd) p.2
  let D (N i : ℕ) := if h : ∃ D,ready N i D then h.choose else 0
  have hPos : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,0≤offThinFreshArchiveShortBill L N i := by
    filter_upwards [hReady] with N hReady
    intro i hi
    obtain ⟨d,hd⟩ := hReady i hi
    have hNon (p : OffThinFreshArchiveShortLayout L) (k j : ℕ) (G : Graph) :
        0≤guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
          (fun G=>|offThinFreshArchiveCellScore N d L p.1.1.val p.1.2.val G base p.2|) k j G := by
      induction k generalizing j G with
      | zero => unfold guardedHostMean; split <;> positivity
      | succ k ih =>
        unfold guardedHostMean
        split
        · exact div_nonneg (Finset.sum_nonneg (fun τ _=>ih (j+1) (removeOffer G τ))) (Nat.cast_nonneg _)
        · exact le_rfl
    unfold offThinFreshArchiveShortBill
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun p _=>?_))
    exact (hNon p i 0 (physicalCompleteGraph N)).trans (hd p d le_rfl)
  refine ⟨D,?_,?_⟩
  · filter_upwards [hReady] with N hReady
    intro i hi d hd
    let T := physicalCompleteOffers N
    let H := offLongRootJointGuard r N
    let F (p : OffThinFreshArchiveShortLayout L) (G : Graph) :=
      offThinFreshArchiveCellScore N d L p.1.1.val p.1.2.val G base p.2
    have hr : ready N i (D N i) := by
      have h := hReady i ((mem_Ico.mp hi).2)
      simpa only [D,dite_eq_left h] using h.choose_spec
    change guardedHostMean T H (fun G=>|offThinOriginalPositiveShortFreshScore N d
      (offShortReleaseCutoff L N) L G base|) i 0 (physicalCompleteGraph N)≤_
    refine (degree_gate_guarded_mean_mono_terminal T H _ (fun G=>(1/2:ℝ)*∑ p : OffThinFreshArchiveShortLayout L,|F p G|)
      i 0 (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
    · rw [off_thin_fresh_archive_short_score_sum N d L G base hg.1.2.2,abs_mul,
        abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    · rw [guardedHostMean_mul,offShortGuardedFiniteSum Finset.univ N i H]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _=>hr p d hd)) (by norm_num)
  · have hSum : Tendsto (fun N : ℕ=>(∑ i∈range (lowerCommonSteps N),offThinFreshArchiveShortBill L N i)/
        (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
      have hCell (p : OffThinFreshArchiveShortLayout L) := off_short_fresh_actual_harmonic L 0 p.1.1.val p.1.2.val
        (by have := p.1.1.isLt; omega) (by have := p.1.2.isLt; omega)
      have h := (tendsto_finsetSum (Finset.univ : Finset (OffThinFreshArchiveShortLayout L))
        (fun p _=>hCell p)).const_mul (1/2:ℝ)
      simp only [Finset.sum_const_zero,mul_zero] at h
      refine h.congr ?_
      intro N
      let price (i : ℕ) (p : OffThinFreshArchiveShortLayout L) :=
        offThinFreshArchiveCellBill L p.1.1.val p.1.2.val N i
      change (1/2:ℝ)*(∑ p : OffThinFreshArchiveShortLayout L,
        (∑ i∈range (lowerCommonSteps N),price i p)/(N:ℝ)^(3/2:ℝ)) =
        (∑ i∈range (lowerCommonSteps N),(1/2:ℝ)*(∑ p : OffThinFreshArchiveShortLayout L,price i p))/
          (N:ℝ)^(3/2:ℝ)
      rw [←Finset.sum_div,←Finset.mul_sum,mul_div_assoc,Finset.sum_comm]
    apply squeeze_zero' _ _ hSum
    · filter_upwards [hPos] with N hPos
      exact div_nonneg (Finset.sum_nonneg (fun i hi=>hPos i (mem_Ico.mp hi).2)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hPos] with N hPos
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_range.mpr (mem_Ico.mp hi).2
      · intro i hi _
        exact hPos i (mem_range.mp hi)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
