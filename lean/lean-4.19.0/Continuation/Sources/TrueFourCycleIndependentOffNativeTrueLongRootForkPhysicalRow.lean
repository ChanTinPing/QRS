module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalResidualPower
public import TrueFourCycleIndependentOffNativeTrueLongRootForkLiveTriangle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A physical spoke's link row is the literal live triangle count at
that edge, not just an absolute star-degree upper envelope. -/
theorem off_long_root_actual_physical_row
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x : GraphVertex G) (v : effectivePhysicalSpoke G x) (h : ℝ) :
    (∑ w : effectivePhysicalSpoke G x,effectivePhysicalLink G x h v w) =
      ((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) v.1.val).card:ℝ)/h := by
  let e := v.1.val
  let s := offEndpoint x.val e
  let T := liveProposals (physicalCompleteOffers N) G
  let A := (univ : Finset (effectivePhysicalSpoke G x)).filter (fun w=>
    s≠offEndpoint x.val w.1.val ∧ edge s (offEndpoint x.val w.1.val)∈G.toFinset)
  let B := edgeHitChoices T e
  have canon (e : Edge) (he : e∈G.toFinset) : e.1<e.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp he))).1
  have hEs : edge x.val s=e := (star_edge_offEndpoint x.val e (canon e v.1.2) v.2).1
  have hxs : x.val≠s := (star_edge_offEndpoint x.val e (canon e v.1.2) v.2).2.symm
  have hFor (w : effectivePhysicalSpoke G x) (hw : w∈A) :
      ∃ q∈B,faceVerts q={x.val,s,offEndpoint x.val w.1.val} := by
    let y := offEndpoint x.val w.1.val
    have hW := star_edge_offEndpoint x.val w.1.val (canon w.1.val w.1.2) w.2
    obtain ⟨q,⟨hq,hv⟩,_⟩ := off_native_link_three_live_offer N G hG x.val s y hxs hW.2.symm
      (mem_filter.mp hw).2.1 (by rw [hEs]; exact v.1.2) (by rw [hW.1]; exact w.1.2) (mem_filter.mp hw).2.2
    have he : e∈q.edges := by
      rw [←hEs]
      exact mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨by rw [hv]; simp,by rw [hv]; simp,hxs⟩)
    exact ⟨q,mem_filter.mpr ⟨hq,he⟩,hv⟩
  have hBack (q : Offer) (hq : q∈B) :
      ∃ w∈A,faceVerts q={x.val,s,offEndpoint x.val w.1.val} := by
    obtain ⟨hT,he⟩ := mem_filter.mp hq
    have hs' := edge_mem_faceEdges_iff.mp (show edge x.val s∈faceEdges q by
      rw [hEs]; exact mem_faceEdges.mpr he)
    obtain ⟨y,hy,hNo⟩ := Finset.exists_mem_not_mem_of_card_lt_card
      (show ({x.val,s}:Finset ℕ).card<(faceVerts q).card by simp [hxs,faceVerts_card])
    have hxy : x.val≠y := by intro h; apply hNo; simp [h]
    have hsy : s≠y := by intro h; apply hNo; simp [h]
    have hTri : faceVerts q={x.val,s,y} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by simp [hxs,hxy,hsy,faceVerts_card])
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact hs'.1
      · exact hs'.2.1
      · exact hy
    have hEdges := off_short_actual_sigma_face_in_host N G q hT
    have hxY : edge x.val y∈G.toFinset :=
      hEdges (edge_mem_faceEdges_iff.mpr ⟨hs'.1,hy,hxy⟩)
    have hsY : edge s y∈G.toFinset :=
      hEdges (edge_mem_faceEdges_iff.mpr ⟨hs'.2.1,hy,hsy⟩)
    let w : effectivePhysicalSpoke G x := ⟨⟨edge x.val y,hxY⟩,spoke_endpoint x.val y⟩
    have hy' : offEndpoint x.val w.1.val=y := off_long_root_neighbor_endpoint x.val y hxy
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,by rw [hy']; exact ⟨hsy,hsY⟩⟩,by rwa [hy']⟩
  let f (w) (hw : w∈A) := Classical.choose (hFor w hw)
  let g (q) (hq : q∈B) := Classical.choose (hBack q hq)
  have hf (w) (hw : w∈A) := Classical.choose_spec (hFor w hw)
  have hg (q) (hq : q∈B) := Classical.choose_spec (hBack q hq)
  have hCard : A.card=B.card := by
    refine Finset.card_bij' f g (fun w hw=>(hf w hw).1) (fun q hq=>(hg q hq).1) ?_ ?_
    · intro w hw
      let w' := g (f w hw) (hf w hw).1
      have hV : ({x.val,s,offEndpoint x.val w'.1.val} : Finset ℕ) =
          {x.val,s,offEndpoint x.val w.1.val} :=
        (hg (f w hw) (hf w hw).1).2.symm.trans (hf w hw).2
      have hMem : offEndpoint x.val w'.1.val∈({x.val,s,offEndpoint x.val w.1.val}:Finset ℕ) := by
        rw [←hV]; simp
      have hNeX := (star_edge_offEndpoint x.val w'.1.val (canon w'.1.val w'.1.2) w'.2).2
      have hNeS : offEndpoint x.val w'.1.val≠s :=
        (mem_filter.mp (hg (f w hw) (hf w hw).1).1).2.1.symm
      simp only [mem_insert,mem_singleton,hNeX,hNeS,false_or] at hMem
      apply Subtype.ext
      apply Subtype.ext
      calc
        _ = edge x.val (offEndpoint x.val w'.1.val) :=
          (star_edge_offEndpoint x.val w'.1.val (canon w'.1.val w'.1.2) w'.2).1.symm
        _ = _ := by rw [hMem,(star_edge_offEndpoint x.val w.1.val (canon w.1.val w.1.2) w.2).1]
    · intro q hq
      exact offer_eq_of_verts_eq ((hf (g q hq) (hg q hq).1).2.trans (hg q hq).2.symm)
  change (∑ w : effectivePhysicalSpoke G x,if s≠offEndpoint x.val w.1.val ∧
    edge s (offEndpoint x.val w.1.val)∈G.toFinset then h⁻¹ else 0)=_
  rw [←Finset.sum_filter]
  change (∑ _w∈A,h⁻¹)=(B.card:ℝ)/h
  rw [Finset.sum_const,nsmul_eq_mul,hCard,div_eq_mul_inv]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
