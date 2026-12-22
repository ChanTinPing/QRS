module

public import TrueFourCycleThinEqualFocusOrientation
public import TrueFourCycleThinJointDebitAssembly
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

private theorem off_thin_positive_fresh_root_keys
    (N d J : ℕ) (G : Graph) (base : Offer) (e : Edge) (w : OffThinForkLayout)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveFreshRootRoster N d J G base e w) :
    z.1=e ∧ z.2.2∈liveProposals (physicalCompleteOffers N) G ∧
      z.2.1.1.length=w.1+1+w.2.1 ∧ z.2.1.2.length=w.1+1+w.2.2 ∧
      ∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<w.1+1 := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hRoot,_⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨f,_,hx⟩ := Finset.mem_biUnion.mp u.property
  obtain ⟨⟨m,n⟩,hmn,hU⟩ := Finset.mem_image.mp hx
  obtain ⟨hPair,_,_,hl,hr,hK⟩ := Finset.mem_filter.mp hmn
  have hm := (Finset.mem_product.mp hPair).1
  have hTip := ((degree_gate_direct_roster_spec _ _ _ _ _ _).mp hm).2.2.1
  have hLeft : m.1 = u.val.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hU
  have hRight : n.1 = u.val.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hU
  have hType : m.2 = u.val.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hU
  refine ⟨hRoot,?_,?_,?_,?_⟩
  · simpa only [hType] using! hTip
  · simpa only [hLeft] using! hl
  · simpa only [hRight] using! hr
  · simpa only [hLeft,hRight] using! hK

/-- The native cells are disjoint even when arm lengths differ at
equal total length. The original common cut and both word lengths
recover all three entries of the cell index. -/
theorem off_thin_positive_fresh_root_layouts_disjoint
    (N d J : ℕ) (G : Graph) (base : Offer) (e : Edge) :
    Pairwise (fun a b => Disjoint (offThinPositiveFreshRootRoster N d J G base e a) (offThinPositiveFreshRootRoster N d J G base e b)) := by
  intro w v hNe
  apply Finset.disjoint_left.mpr
  intro z hw hv
  obtain ⟨_,_,hl,hr,hk⟩ := off_thin_positive_fresh_root_keys N d J G base e w z hw
  obtain ⟨_,_,hl',hr',hk'⟩ := off_thin_positive_fresh_root_keys N d J G base e v z hv
  have hCommon : w.1=v.1 := by
    have h₁ := (hk v.1).mp ((hk' v.1).mpr (by omega))
    have h₂ := (hk' w.1).mp ((hk w.1).mpr (by omega))
    omega
  exact hNe (Prod.ext hCommon (Prod.ext (by omega) (by omega)))

/-- Host contribution on the original one-orientation bank of the
same native ordinary derivative. Only membership is restricted. -/
def offThinPositiveFreshNativeScore
    (N d J L : ℕ) (G : Graph) (base : Offer) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>
    decide (z∈offThinPositiveFreshOriginalAtType N d J L G base z.1 z.2.2)) true

theorem off_thin_positive_fresh_native_score_roster
    (N d J L : ℕ) (G : Graph) (base : Offer) :
    let T := liveProposals (physicalCompleteOffers N) G
    let R := offThinForkLongRetained J L
    let F (e : Edge) (b : ℝ) := ∑ w∈R,∑ z∈offThinPositiveFreshRootRoster N d J G base e w,
      degreeGateNativeMarkedCoefficient N d G 1 b z
    offThinPositiveFreshNativeScore N d J L G base=
      (∑ e∈G.toFinset,offShortReleaseActualGradient N base G e*
        (∫ b in (0:ℝ)..1,(1-b)*F e b))/(T.card:ℝ) := by
  intro T R F
  unfold offThinPositiveFreshNativeScore offThinNativeSignedSector
  apply congrArg (fun y : ℝ => y / (T.card:ℝ))
  apply Finset.sum_congr rfl
  intro e _he
  apply congrArg (fun y : ℝ => offShortReleaseActualGradient N base G e * y)
  let A := R.biUnion (offThinPositiveFreshRootRoster N d J G base e)
  have hT : ∀ z∈A,z.2.2∈T := by
    intro z hz
    obtain ⟨w,_,hW⟩ := Finset.mem_biUnion.mp hz
    exact (off_thin_positive_fresh_root_keys N d J G base e w z hW).2.1
  let H (τ : Offer) (b : ℝ) := (1-b)*
    ∑ z∈offThinPositiveFreshOriginalAtType N d J L G base e τ,
      degreeGateNativeMarkedCoefficient N d G 1 b z
  have hSum (τ : Offer) (b : ℝ) :
      (1-b)*(2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>
        decide (z∈offThinPositiveFreshOriginalAtType N d J L G base z.1 z.2.2)=true),
          degreeGateNativeMarkedCoefficient N d G 1 b z)=H τ b := by
    unfold H
    have hFilter :
        (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>
          decide (z∈offThinPositiveFreshOriginalAtType N d J L G base z.1 z.2.2)=true) =
        (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>
          z∈offThinPositiveFreshOriginalAtType N d J L G base e τ) := by
      ext z
      constructor <;> intro hz
      · obtain ⟨hZ,hTag⟩ := Finset.mem_filter.mp hz
        have hKeys : z.1=e ∧ z.2.2=τ := by
          obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hZ)
          exact ⟨rfl,rfl⟩
        exact Finset.mem_filter.mpr ⟨hZ,by simpa only [hKeys.1,hKeys.2] using of_decide_eq_true hTag⟩
      · obtain ⟨hZ,hTag⟩ := Finset.mem_filter.mp hz
        have hKeys : z.1=e ∧ z.2.2=τ := by
          obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hZ)
          exact ⟨rfl,rfl⟩
        exact Finset.mem_filter.mpr ⟨hZ,decide_eq_true (by simpa only [hKeys.1,hKeys.2] using hTag)⟩
    rw [hFilter]
    exact congrArg (fun x : ℝ=>(1-b)*x)
      (off_thin_positive_fresh_original_type_exact N d J L G base e τ b).symm
  have hCont (τ : Offer) : Continuous (H τ) :=
    (continuous_const.sub continuous_id).mul
      (continuous_finsetSum _ (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z))
  trans ∑ τ∈T,∫ b in (0:ℝ)..1,H τ b
  · refine Finset.sum_congr rfl ?_
    intro τ _
    apply intervalIntegral.integral_congr
    intro b _
    refine Eq.trans ?_ (hSum τ b)
    apply congrArg (fun x : ℝ=>(1-b)*(2*x))
    refine Finset.sum_congr ?_ (fun _ _=>rfl)
    ext z
    simp only [Finset.mem_filter]
  rw [←intervalIntegral.integral_finsetSum (f:=H) (fun τ _=>(hCont τ).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro b _
  have hPairs : ∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 b z=F e b := by
    unfold A F
    apply Finset.sum_biUnion
    intro i _ j _ hij
    exact off_thin_positive_fresh_root_layouts_disjoint N d J G base e hij
  dsimp only
  rw [←hPairs,←Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.2.2) hT]
  simp only [H,offThinPositiveFreshOriginalAtType,A,R,←Finset.mul_sum]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
