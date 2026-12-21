module

public import TrueFourCycleThinOriginalOrientation
public import TrueFourCycleThinJointDebitAssembly
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

theorem off_thin_native_cell_live_keys (N d l r k : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    z.1∈G.toFinset ∧ z.2.2∈liveProposals (physicalCompleteOffers N) G := by
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hMN,rfl⟩ := Finset.mem_image.mp hX
  have hm := (Finset.mem_product.mp (Finset.mem_filter.mp hMN).1).1
  exact ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp he).2,
    ((degree_gate_direct_roster_spec _ _ _ _ _ _).mp hm).2.2.1⟩

/-- Whole actual host signed sector from a symmetric ordered native
bank. The same physical root gradient, live denominator, and dial
remain after replacing the original orientation factor exactly. -/
theorem off_thin_original_symmetric_sector_score
    (N d : ℕ) (G : Graph) (base : Offer)
    (A : Finset DegreeGateHostMarkedObject)
    (hA : ∀ z∈A,∃ l r k,z∈degreeGateNativeMarkedSector N d l r k G)
    (hSwap : ∀ z∈A,offNativeSwapMarks z∈A) :
    let T := liveProposals (physicalCompleteOffers N) G
    offThinNativeSignedSector N d G base (fun z=>decide (z∈A)) true=
      ∫ b in (0:ℝ)..1,(1-b)*
        ((∑ z∈A,offShortReleaseActualGradient N base G z.1*
          degreeGateNativeMarkedCoefficient N d G 1 b z)/(T.card:ℝ)) := by
  intro T
  let E := G.toFinset
  let g := offShortReleaseActualGradient N base G
  let B (e : Edge) (τ : Offer) := (A.filter (fun z=>z.1=e)).filter (fun z=>z.2.2=τ)
  let c (b : ℝ) := degreeGateNativeMarkedCoefficient N d G 1 b
  let f (e : Edge) (τ : Offer) (b : ℝ) := (1-b)*(∑ z∈B e τ,c b z)
  have hLeft (e : Edge) (τ : Offer) (b : ℝ) : (1-b)*
    (2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>decide (z∈A)=true),c b z)=
      f e τ b := by
    have hExact := off_thin_native_ordered_group_two_mul N d G e τ (B e τ)
      (fun z hz=>⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,(Finset.mem_filter.mp hz).2⟩)
      (fun z hz=>hA z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
      (fun z hz=>Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hSwap z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩,(Finset.mem_filter.mp hz).2⟩) b
    have hFilter :
        (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>decide (z∈A)=true) =
          (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>z∈B e τ) := by
      ext z
      by_cases hz : z∈longInjectiveOriginalRootMarkBank N d G e τ
      · have hKeys : z.1=e ∧ z.2.2=τ := by
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
          exact ⟨rfl,rfl⟩
        simp [hz,B,hKeys]
      · simp [hz]
    rw [hFilter]
    exact congrArg (fun y : ℝ=>(1-b)*y) hExact.symm
  have hCont (e : Edge) (τ : Offer) : Continuous (f e τ) :=
    ((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).sub continuous_id).mul
      (continuous_finset_sum (B e τ) (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z))
  have hRoot (z : DegreeGateHostMarkedObject) (hz : z∈A) : z.1∈E := by
    obtain ⟨l,r,k,h⟩ := hA z hz
    exact (off_thin_native_cell_live_keys N d l r k G z h).1
  have hType (e : Edge) (z : DegreeGateHostMarkedObject) (hz : z∈A.filter (fun z=>z.1=e)) : z.2.2∈T := by
    obtain ⟨l,r,k,h⟩ := hA z (Finset.mem_filter.mp hz).1
    exact (off_thin_native_cell_live_keys N d l r k G z h).2
  have hRootSum (e : Edge) (b : ℝ) :
      (∑ τ∈T,f e τ b)=(1-b)*(∑ z∈A.filter (fun z=>z.1=e),c b z) := by
    unfold f B
    rw [←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.2.2) (hType e)]
  have hPoint (b : ℝ) :
      (∑ e∈E,g e*(∑ τ∈T,f e τ b))/(T.card:ℝ)=
        (1-b)*((∑ z∈A,g z.1*c b z)/(T.card:ℝ)) := by
    simp_rw [hRootSum]
    have hG (e : Edge) :
        g e*(∑ z∈A.filter (fun z=>z.1=e),c b z)=
          ∑ z∈A.filter (fun z=>z.1=e),g z.1*c b z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z hz=>by rw [(Finset.mem_filter.mp hz).2])
    simp_rw [show ∀ e v : ℝ,e*((1-b)*v)=(1-b)*(e*v) by intros; ring,hG]
    rw [←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1) hRoot,mul_div_assoc]
  trans (∑ e∈E,g e*(∑ τ∈T,∫ b in (0:ℝ)..1,f e τ b))/(T.card:ℝ)
  · unfold offThinNativeSignedSector
    apply congrArg (fun x : ℝ=>x/(T.card:ℝ))
    refine Finset.sum_congr rfl ?_
    intro e _
    apply congrArg (fun x : ℝ=>g e*x)
    refine Finset.sum_congr rfl ?_
    intro τ _
    apply intervalIntegral.integral_congr
    intro b _
    refine Eq.trans ?_ (hLeft e τ b)
    apply congrArg (fun x : ℝ=>(1-b)*(2*x))
    refine Finset.sum_congr ?_ (fun _ _=>rfl)
    ext z
    simp only [Finset.mem_filter]
  have hIntegral (e : Edge) :
      (∫ b in (0:ℝ)..1,(∑ τ∈T,f e τ b))=∑ τ∈T,∫ b in (0:ℝ)..1,f e τ b :=
    intervalIntegral.integral_finset_sum (f:=f e) (fun τ _=>(hCont e τ).intervalIntegrable _ _)
  have hTotal : (∫ b in (0:ℝ)..1,∑ e∈E,g e*(∑ τ∈T,f e τ b))=
      ∑ e∈E,∫ b in (0:ℝ)..1,g e*(∑ τ∈T,f e τ b) :=
    intervalIntegral.integral_finset_sum (f:=fun e b=>g e*(∑ τ∈T,f e τ b))
      (fun e _=>(((continuous_const : Continuous (fun _ : ℝ=>g e)).mul
        (continuous_finset_sum T (fun τ _=>hCont e τ)))).intervalIntegrable _ _)
  simp_rw [←hIntegral,←intervalIntegral.integral_const_mul]
  rw [←hTotal,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr (fun b _=>hPoint b)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
