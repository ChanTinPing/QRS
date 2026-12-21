module

public import TrueFourCycleThinPositiveOldOriginalBridge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval Topology
noncomputable section

def offThinOriginalPositiveOld (N d J L : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : Prop :=
  offThinOriginalMarkTag N d L G base z=.returnOld ∧
    0<longInjectiveCommonCount z ∧
    z.2.1.1.length+(z.2.1.2.length-longInjectiveCommonCount z)≤J

def offThinOriginalPositiveOldScore (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (offThinOriginalPositiveOld N d J L G base z)) true

/-- For the original physical mark bank the two old rectangle cells
partition the literal positive old restriction before the dial and
the same-host absolute value. -/
theorem off_thin_original_positive_old_score_split (N d J L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinOriginalPositiveOldScore N d J L G base=
      offThinPositiveOldShortScore N d J L G base+offThinPositiveOldLongScore N d J L G base := by
  have hS := off_thin_positive_old_score_original_partition N d J L G base true hG
  have hL := off_thin_positive_old_score_original_partition N d J L G base false hG
  simp at hS hL
  rw [hS,hL]
  let A (e : Edge) (τ : Offer) := longInjectiveOriginalRootMarkBank N d G e τ
  let U (e : Edge) (τ : Offer) := (A e τ).filter (offThinOriginalPositiveOld N d J L G base)
  let V (e : Edge) (τ : Offer) (q : Bool) :=
    (A e τ).filter (offThinOriginalPositiveOldRetained N d J L G base q)
  have hParts (e : Edge) (τ : Offer) : U e τ=V e τ true∪V e τ false := by
    ext z
    by_cases h : longInjectiveRawRect L z <;>
      simp [U,V,offThinOriginalPositiveOldRetained,offThinOriginalPositiveOld,h,and_assoc]
  have hDis (e : Edge) (τ : Offer) : Disjoint (V e τ true) (V e τ false) := by
    apply Finset.disjoint_left.mpr
    intro z ht hf
    have h₁ := (Finset.mem_filter.mp ht).2.2.2.2
    have h₂ := (Finset.mem_filter.mp hf).2.2.2.2
    exact (show true≠false by decide) (h₁.symm.trans h₂)
  let c (b : ℝ) := degreeGateNativeMarkedCoefficient N d G 1 b
  let f (e : Edge) (τ : Offer) (q : Bool) (b : ℝ) := (1-b)*(2*∑ z∈V e τ q,c b z)
  have hCont (e : Edge) (τ : Offer) (q : Bool) : Continuous (f e τ q) :=
    (continuous_const.sub continuous_id).mul (continuous_const.mul
      (continuous_finset_sum _ (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z)))
  have hDial (e : Edge) (τ : Offer) (b : ℝ) :
      (1-b)*(2*∑ z∈U e τ,c b z)=f e τ true b+f e τ false b := by
    rw [hParts,Finset.sum_union (hDis e τ)]
    unfold f
    ring
  have hInt (e : Edge) (τ : Offer) :
      (∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈U e τ,c b z)) =
        (∫ b in (0:ℝ)..1,f e τ true b)+(∫ b in (0:ℝ)..1,f e τ false b) := by
    simp_rw [hDial]
    exact intervalIntegral.integral_add ((hCont e τ true).intervalIntegrable _ _)
      ((hCont e τ false).intervalIntegrable _ _)
  unfold offThinOriginalPositiveOldScore offThinNativeSignedSector
  simp only [decide_eq_true_eq]
  let T := liveProposals (physicalCompleteOffers N) G
  let g := offShortReleaseActualGradient N base G
  change
    (∑ e∈G.toFinset,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈U e τ,c b z)))/(T.card:ℝ)=
      (∑ e∈G.toFinset,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,f e τ true b))/(T.card:ℝ)+
        (∑ e∈G.toFinset,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,f e τ false b))/(T.card:ℝ)
  simp only [hInt,Finset.sum_add_distrib,mul_add,add_div]

/-- The entire retained positive-common old sector now has one
all-depth payment on the original accepted thin law. The combined
bound is an annealed absolute value of the signed same-host score. -/
theorem off_thin_original_positive_old_abs_annealed (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i
          (fun G=>|offThinOriginalPositiveOldScore N d (longInjectiveMiddleLogCut N 10) L G base|)≤B N i) ∧
      Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨L₀,hL⟩ := off_thin_positive_old_long_actual_abs_annealed r base
  refine ⟨L₀,?_⟩
  intro L hCut
  obtain ⟨Ds,hS,hSsum⟩ := off_thin_positive_old_short_actual_abs_annealed r L base
  obtain ⟨Dl,Bl,hL,hLsum⟩ := hL L hCut
  let D (N i : ℕ) := max (Ds N i) (Dl N i)
  let B (N i : ℕ) := offThinPositiveOldShortBill L N i+Bl N i
  refine ⟨D,B,?_,?_⟩
  · filter_upwards [hS,hL] with N hS hL
    intro i hi d hd
    let J := longInjectiveMiddleLogCut N 10
    let T := physicalCompleteOffers N
    let H := offLongRootJointGuard r N
    let F (G : Graph) := |offThinOriginalPositiveOldScore N d J L G base|
    let X (G : Graph) := |offThinPositiveOldShortScore N d J L G base|
    let Y (G : Graph) := |offThinPositiveOldLongScore N d J L G base|
    have hs := hS i hi d ((le_max_left _ _).trans hd)
    have hl := hL i hi d ((le_max_right _ _).trans hd)
    change guardedHostMean T H F i 0 (physicalCompleteGraph N)≤B N i
    have hPt (G : Graph) (hg : H i G) : F G≤X G+Y G := by
      unfold F X Y
      rw [off_thin_original_positive_old_score_split N d J L G base hg.1.2.2]
      exact abs_add_le _ _
    refine (degree_gate_guarded_mean_mono_terminal T H F (fun G=>X G+Y G)
      i 0 (physicalCompleteGraph N) (fun G hg => hPt G (by simpa only [Nat.zero_add] using hg))).trans ?_
    rw [degree_gate_guarded_mean_add]
    exact add_le_add hs hl
  · simpa only [B,Finset.sum_add_distrib,add_div,add_zero] using hSsum.add hLsum

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
