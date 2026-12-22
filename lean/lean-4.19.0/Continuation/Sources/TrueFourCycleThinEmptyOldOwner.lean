module

public import TrueFourCycleThinEmptyOldLongAnnealed
public import TrueFourCycleThinEmptyShortAnnealed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval Topology
noncomputable section

def offThinOriginalEmptyOld (N d J L : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : Prop :=
  offThinOriginalMarkTag N d L G base z=.returnOld ∧ longInjectiveCommonCount z=0 ∧
    z.2.1.1.length+z.2.1.2.length≤J

def offThinOriginalEmptyOldScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (offThinOriginalEmptyOld N d J L G base z)) true

def offThinOriginalShortEmptyFresh (N d J L : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : Prop :=
  offThinOriginalMarkTag N d L G base z=.returnShort ∧ longInjectiveCommonCount z=0 ∧
    z.2.1.1.length+z.2.1.2.length≤J ∧ longInjectiveRawRect L z

set_option maxHeartbeats 600000 in
theorem off_thin_empty_short_fresh_score_original (N d J L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinEmptyShortScore N d J L G base false=
      offThinNativeSignedSector N d G base
        (fun z=>decide (offThinOriginalShortEmptyFresh N d J L G base z)) true := by
  have hBank (e : Edge) (he : e∈G.toFinset) (τ : Offer) :
      (longInjectiveOriginalRootMarkBank N d G e τ).filter
        (fun z=>decide (z∈offThinEmptyShortBank N d J L G base false)=true)=
      (longInjectiveOriginalRootMarkBank N d G e τ).filter
        (fun z=>decide (offThinOriginalShortEmptyFresh N d J L G base z)=true) := by
    ext z
    by_cases hz : z∈longInjectiveOriginalRootMarkBank N d G e τ
    · have hFull := longInjective_original_root_mark_native_sector N d G e τ
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),
          List.mem_toFinset.mp he⟩) z hz
      simp only [Finset.mem_filter,hz,true_and,decide_eq_true_eq]
      simpa only [offThinOriginalShortEmptyFresh,ite_false,
        Bool.false_eq_true] using off_thin_empty_short_original_membership N d J L G base false z hFull
    · simp [hz]
  dsimp only [offThinEmptyShortScore,offThinNativeSignedSector]
  apply congrArg (fun t : ℝ => t / ((liveProposals (physicalCompleteOffers N) G).card:ℝ))
  apply Finset.sum_congr rfl
  intro e he
  apply congrArg (fun t : ℝ => offShortReleaseActualGradient N base G e * t)
  apply Finset.sum_congr rfl
  intro τ _
  apply congrArg (fun Q : Finset DegreeGateHostMarkedObject =>
    ∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈Q,degreeGateNativeMarkedCoefficient N d G 1 b z))
  ext z
  simpa only [Finset.mem_filter,decide_eq_true_eq] using (Finset.ext_iff.mp (hBank e he τ) z)

/-- Partition the original zero-common old marks using the true
arm rectangle. Each host's two contributions add before taking abs. -/
theorem off_thin_original_empty_old_score_split (N d J L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinOriginalEmptyOldScore N d J L G base=
      offThinEmptyShortScore N d J L G base true+offThinEmptyOldLongScore N d J L G base := by
  let A (e : Edge) (τ : Offer) := longInjectiveOriginalRootMarkBank N d G e τ
  let U (e : Edge) (τ : Offer) := (A e τ).filter (offThinOriginalEmptyOld N d J L G base)
  let V (e : Edge) (τ : Offer) (q : Bool) :=
    (A e τ).filter (fun z=>z∈if q then offThinEmptyShortBank N d J L G base true
      else offThinEmptyOldLongBank N d J L G base)
  have hParts (e : Edge) (he : e∈G.toFinset) (τ : Offer) :
      U e τ=V e τ true∪V e τ false ∧ Disjoint (V e τ true) (V e τ false) := by
    have hFields (z : DegreeGateHostMarkedObject) (hz : z∈A e τ) :=
      longInjective_original_root_mark_native_sector N d G e τ
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),
          List.mem_toFinset.mp he⟩) z hz
    have hS (z : DegreeGateHostMarkedObject) (hz : z∈A e τ) :
        z∈V e τ true ↔ offThinOriginalEmptyOld N d J L G base z∧longInjectiveRawRect L z := by
      simpa only [V,ite_true,Finset.mem_filter,hz,true_and,offThinOriginalEmptyOld,and_assoc] using
        off_thin_empty_short_original_membership N d J L G base true z (hFields z hz)
    have hL (z : DegreeGateHostMarkedObject) (hz : z∈A e τ) :
        z∈V e τ false ↔ offThinOriginalEmptyOld N d J L G base z∧¬longInjectiveRawRect L z := by
      simpa only [V,Bool.false_eq_true,ite_false,Finset.mem_filter,hz,true_and,offThinOriginalEmptyOld,and_assoc] using
        off_thin_empty_old_long_original_membership N d J L G base z (hFields z hz)
    refine ⟨?_,?_⟩
    · ext z
      by_cases hz : z∈A e τ
      · rw [Finset.mem_union,hS z hz,hL z hz]
        simp only [U,Finset.mem_filter,hz,true_and]
        tauto
      · simp [U,V,hz]
    · exact Finset.disjoint_left.mpr (fun z hs hl=>
        ((hL z (Finset.mem_filter.mp hs).1).mp hl).2 (((hS z (Finset.mem_filter.mp hs).1).mp hs).2))
  let c (b : ℝ) := degreeGateNativeMarkedCoefficient N d G 1 b
  let f (e : Edge) (τ : Offer) (q : Bool) (b : ℝ) := (1-b)*(2*∑ z∈V e τ q,c b z)
  have hCont (e : Edge) (τ : Offer) (q : Bool) : Continuous (f e τ q) :=
    (continuous_const.sub continuous_id).mul (continuous_const.mul
      (continuous_finsetSum _ (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z)))
  have hInt (e : Edge) (he : e∈G.toFinset) (τ : Offer) :
      (∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈U e τ,c b z)) =
        (∫ b in (0:ℝ)..1,f e τ true b)+(∫ b in (0:ℝ)..1,f e τ false b) := by
    have hDial (b : ℝ) : (1-b)*(2*∑ z∈U e τ,c b z)=f e τ true b+f e τ false b := by
      rw [(hParts e he τ).1,Finset.sum_union (hParts e he τ).2]
      unfold f
      ring
    simp_rw [hDial]
    exact intervalIntegral.integral_add ((hCont e τ true).intervalIntegrable _ _)
      ((hCont e τ false).intervalIntegrable _ _)
  unfold offThinOriginalEmptyOldScore offThinEmptyShortScore offThinEmptyOldLongScore offThinNativeSignedSector
  simp only [decide_eq_true_eq]
  let T := liveProposals (physicalCompleteOffers N) G
  let g := offShortReleaseActualGradient N base G
  change
    (∑ e∈G.toFinset,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈U e τ,c b z)))/(T.card:ℝ)=
      (∑ e∈G.toFinset,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,f e τ true b))/(T.card:ℝ)+
        (∑ e∈G.toFinset,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,f e τ false b))/(T.card:ℝ)
  rw [←add_div,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  simp only [hInt e he,Finset.sum_add_distrib,mul_add]


/-- The entire retained zero-common old sector now has one
all-depth payment on the original accepted thin law. The combined
bound is an annealed absolute value of the signed same-host score. -/
theorem off_thin_original_empty_old_abs_annealed (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinOriginalEmptyOldScore N d (longInjectiveMiddleLogCut N 10) L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨L₀,hL⟩ := off_thin_empty_old_long_actual_abs_annealed r base
  refine ⟨L₀,?_⟩
  intro L hCut
  obtain ⟨Ds,hS,hSsum⟩ := off_thin_empty_short_actual_abs_annealed r L base true
  obtain ⟨Dl,Bl,hL,hLsum⟩ := hL L hCut
  let D (N i : ℕ) := max (Ds N i) (Dl N i)
  let B (N i : ℕ) := offThinEmptyShortBill L N i+Bl N i
  refine ⟨D,B,?_,?_⟩
  · filter_upwards [hS,hL] with N hS hL
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let T := physicalCompleteOffers N
    let H := offLongRootJointGuard r N
    let F (G : Graph) := |offThinOriginalEmptyOldScore N d J L G base|
    let X (G : Graph) := |offThinEmptyShortScore N d J L G base true|
    let Y (G : Graph) := |offThinEmptyOldLongScore N d J L G base|
    have hs := hS i hi d ((le_max_left _ _).trans hd)
    have hl := hL i hi d ((le_max_right _ _).trans hd)
    change guardedHostMean T H F i 0 (physicalCompleteGraph N)≤B N i
    have hPt (G : Graph) (hg : H i G) : F G≤X G+Y G := by
      unfold F X Y
      rw [off_thin_original_empty_old_score_split N d J L G base hg.1.2.2]
      exact abs_add_le _ _
    refine (degree_gate_guarded_mean_mono_terminal T H F (fun G=>X G+Y G)
      i 0 (physicalCompleteGraph N) (fun G hg=>hPt G (by simpa only [Nat.zero_add] using hg))).trans ?_
    rw [degree_gate_guarded_mean_add]
    exact add_le_add hs hl
  · simpa only [B,Finset.sum_add_distrib,add_div,add_zero] using hSsum.add hLsum

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
