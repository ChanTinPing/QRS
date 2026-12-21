module

public import TrueFourCycleThinNestedNativeCoverage
public import TrueFourCycleThinSymmetricSectorScore
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinOriginalBank (N d : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  G.toFinset.biUnion (fun e=>
    (liveProposals (physicalCompleteOffers N) G).biUnion (longInjectiveOriginalRootMarkBank N d G e))

private theorem off_thin_original_bank_key (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer)
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e τ) :
    z.1=e ∧ z.2.2=τ := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  exact ⟨rfl,rfl⟩

theorem off_thin_original_bank_mem (N d : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject) :
    z∈offThinOriginalBank N d G ↔
      z.1∈G.toFinset ∧ z.2.2∈liveProposals (physicalCompleteOffers N) G ∧
        z∈longInjectiveOriginalRootMarkBank N d G z.1 z.2.2 := by
  constructor
  · intro hz
    obtain ⟨e,he,hw⟩ := mem_biUnion.mp hz
    obtain ⟨τ,hτ,hz⟩ := mem_biUnion.mp hw
    obtain ⟨hL,hR⟩ := off_thin_original_bank_key N d G e τ z hz
    exact ⟨hL.symm ▸ he,hR.symm ▸ hτ,by rwa [hL,hR]⟩
  · rintro ⟨he,hτ,hz⟩
    exact mem_biUnion.mpr ⟨z.1,he,mem_biUnion.mpr ⟨z.2.2,hτ,hz⟩⟩

theorem off_thin_original_bank_native (N d : ℕ) (G : Graph)
    (hG : G.Sublist (physicalCompleteGraph N)) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinOriginalBank N d G) :
    z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G := by
  obtain ⟨hE,_,hZ⟩ := (off_thin_original_bank_mem N d G z).mp hz
  have hE' := List.mem_toFinset.mp hE
  exact longInjective_original_root_mark_native_sector N d G z.1 z.2.2
    (mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset hE'),hE'⟩) z hZ

/-- Join the disjoint physical roots and offered types before
integration. The original orientation multiplicity stays at two. -/
theorem off_thin_original_bank_score (N d : ℕ) (G : Graph) (base : Offer)
    (P : DegreeGateHostMarkedObject→Prop) :
    offThinNativeSignedSector N d G base (fun z=>decide (P z)) true=
      ∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N d G
        ((offThinOriginalBank N d G).filter P) (offShortReleaseActualGradient N base G) b := by
  let A := (offThinOriginalBank N d G).filter P
  let E := G.toFinset
  let T := liveProposals (physicalCompleteOffers N) G
  let g := offShortReleaseActualGradient N base G
  let c (b : ℝ) := degreeGateNativeMarkedCoefficient N d G 1 b
  let R (e : Edge) (τ : Offer) := A.filter (fun z=>z.1=e ∧ z.2.2=τ)
  have hFilter (e : Edge) (he : e∈E) (τ : Offer) (hτ : τ∈T) :
      (longInjectiveOriginalRootMarkBank N d G e τ).filter P=R e τ := by
    ext z
    simp only [R,A,mem_filter,off_thin_original_bank_mem]
    constructor
    · rintro ⟨hz,hzP⟩
      obtain ⟨hL,hR⟩ := off_thin_original_bank_key N d G e τ z hz
      exact ⟨⟨⟨hL.symm ▸ he,hR.symm ▸ hτ,by rwa [hL,hR]⟩,hzP⟩,hL,hR⟩
    · rintro ⟨⟨⟨_,_,hz⟩,hzP⟩,hL,hR⟩
      exact ⟨by simpa only [hL,hR] using hz,hzP⟩
  let F (e : Edge) (τ : Offer) (b : ℝ) :=
    (1-b)*(2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e τ).filter P,c b z)
  have hCont (e : Edge) (τ : Offer) : Continuous (F e τ) :=
    ((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).sub continuous_id).mul
      ((continuous_const : Continuous (fun _ : ℝ=>(2:ℝ))).mul
        (continuous_finset_sum ((longInjectiveOriginalRootMarkBank N d G e τ).filter P)
          (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z)))
  trans (∑ e∈E,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,F e τ b))/(T.card:ℝ)
  · unfold offThinNativeSignedSector
    apply congrArg (fun x : ℝ=>x/(T.card:ℝ))
    refine Finset.sum_congr rfl ?_
    intro e _
    apply congrArg (fun x : ℝ=>g e*x)
    refine Finset.sum_congr rfl ?_
    intro τ _
    apply intervalIntegral.integral_congr
    intro b _
    apply congrArg (fun x : ℝ=>(1-b)*(2*x))
    refine Finset.sum_congr ?_ (fun _ _=>rfl)
    ext z
    simp only [Finset.mem_filter,decide_eq_true_eq]
  have hIntegral (e : Edge) :
      (∫ b in (0:ℝ)..1,(∑ τ∈T,F e τ b))=∑ τ∈T,∫ b in (0:ℝ)..1,F e τ b :=
    intervalIntegral.integral_finset_sum (f:=F e) (fun τ _=>(hCont e τ).intervalIntegrable _ _)
  have hTotal : (∫ b in (0:ℝ)..1,∑ e∈E,g e*(∑ τ∈T,F e τ b))=
      ∑ e∈E,∫ b in (0:ℝ)..1,g e*(∑ τ∈T,F e τ b) :=
    intervalIntegral.integral_finset_sum (f:=fun e b=>g e*(∑ τ∈T,F e τ b))
      (fun e _=>(((continuous_const : Continuous (fun _ : ℝ=>g e)).mul
        (continuous_finset_sum T (fun τ _=>hCont e τ)))).intervalIntegrable _ _)
  simp_rw [←hIntegral,←intervalIntegral.integral_const_mul]
  rw [←hTotal,←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro b _
  have hKeys : ∀ z∈A,z.1∈E ∧ z.2.2∈T := by
    intro z hz
    have H := (off_thin_original_bank_mem N d G z).mp (mem_filter.mp hz).1
    exact ⟨H.1,H.2.1⟩
  have hRow (e : Edge) (he : e∈E) :
      (∑ τ∈T,F e τ b)=(1-b)*(2*∑ z∈A.filter (fun z=>z.1=e),c b z) := by
    unfold F
    rw [←Finset.mul_sum,←Finset.mul_sum]
    apply congrArg (fun x : ℝ=>(1-b)*(2*x))
    calc
      _ = ∑ τ∈T,∑ z∈R e τ,c b z := sum_congr rfl (fun τ hτ=>by rw [hFilter e he τ hτ])
      _ = _ := by
        have hMap : ∀ z∈A.filter (fun z=>z.1=e),z.2.2∈T :=
          fun z hz=>(hKeys z (mem_filter.mp hz).1).2
        simpa only [R,filter_filter] using
          (Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.2.2) hMap (c b))
  simp only [offNativeRetainedDialScore]
  rw [show (∑ e∈E,g e*(∑ τ∈T,F e τ b))=
      (1-b)* (2*∑ e∈E,∑ z∈A.filter (fun z=>z.1=e),g z.1*c b z) by
    rw [←mul_assoc,Finset.mul_sum]
    apply sum_congr rfl
    intro e he
    rw [hRow e he]
    have hGroup : (∑ z∈A.filter (fun z=>z.1=e),g z.1*c b z)=
        g e*(∑ z∈A.filter (fun z=>z.1=e),c b z) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun z hz=>by rw [(mem_filter.mp hz).2])
    rw [hGroup]
    ring,
    Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1)
      (fun z hz=>(hKeys z hz).1),mul_div_assoc]

/-- The score identity also holds with the decision procedure supplied
by a concrete cell predicate. The same procedure filters the bank. -/
theorem off_thin_original_cell_bank_score (N d : ℕ) (G : Graph) (base : Offer)
    (P : DegreeGateHostMarkedObject→Prop) [inst : DecidablePred P] :
    offThinNativeSignedSector N d G base (fun z=>decide (P z)) true=
      ∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N d G
        ((offThinOriginalBank N d G).filter P) (offShortReleaseActualGradient N base G) b := by
  have he : inst=(fun z=>Classical.propDecidable (P z) : DecidablePred P) := Subsingleton.elim _ _
  rw [he]
  exact off_thin_original_bank_score N d G base P

#print axioms off_thin_original_bank_score

theorem off_thin_original_bank_score_congr (N d : ℕ) (G : Graph) (base : Offer)
    (P Q : DegreeGateHostMarkedObject→Prop)
    (h : ∀ z∈offThinOriginalBank N d G,P z↔Q z) :
    offThinNativeSignedSector N d G base (fun z=>decide (P z)) true=
      offThinNativeSignedSector N d G base (fun z=>decide (Q z)) true := by
  rw [off_thin_original_bank_score,off_thin_original_bank_score]
  have H : (offThinOriginalBank N d G).filter P=(offThinOriginalBank N d G).filter Q := by
    ext z
    by_cases hz : z∈offThinOriginalBank N d G
    · simp only [mem_filter,hz,true_and,h z hz]
    · simp [hz]
  rw [H]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
