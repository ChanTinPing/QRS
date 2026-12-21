module

public import TrueFourCycleLongInjectivePhysicalFrameFull
public import BookPrivateCavityWheelHazard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- On the complete offer roster each eligible link row entry is one,
and only one, actual live triangle through the fixed spoke. -/
theorem longInjective_physical_link_row_exact
    (N : ℕ) (G : Graph) (u : GraphVertex G) (hS : ∀ e∈G.toFinset,e.1<e.2)
    (hN : ∀ e∈G.toFinset,e.2<N) (D : ℝ) (x : LongInjectiveNeighbour G u) :
    let E := longInjective_neighbour_spoke G u hS
    (∑ j,effectivePhysicalLink G u D (E x) j) =
      ((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) (edge u.val x.val)).card:ℝ)*D⁻¹ := by
  classical
  intro E
  letI : Fintype (LongInjectiveNeighbour G u) := Fintype.ofEquiv _ E.symm
  let T := liveProposals (physicalCompleteOffers N) G
  let R (v : LongInjectiveNeighbour G u) := v.val≠x.val ∧ edge x.val v.val∈G
  let Hit := edgeHitChoices T (edge u.val x.val)
  have bounds (v : LongInjectiveNeighbour G u) : u.val<N ∧ v.val<N := by
    have h := hN _ (List.mem_toFinset.mpr v.property.2)
    rcases le_total u.val v.val with hh|hh
    · rw [edge_of_le hh] at h
      exact ⟨hh.trans_lt h,h⟩
    · rw [edge_comm u.val v.val,edge_of_le hh] at h
      exact ⟨h,hh.trans_lt h⟩
  have hRel (v : {v : LongInjectiveNeighbour G u // R v}) :
      ∃! t : Offer,t∈T ∧ faceVerts t={u.val,x.val,v.val.val} :=
    (longInjective_physical_seam_iff N G u.val x.val v.val.val (bounds x).1
      (bounds x).2 (bounds v.val).2 x.property.1.symm v.val.property.1.symm
      v.property.1.symm x.property.2 v.val.property.2).mp v.property.2
  let getOffer (v : {v : LongInjectiveNeighbour G u // R v}) := Classical.choose (hRel v).exists
  have hGet (v : {v : LongInjectiveNeighbour G u // R v}) :=
    Classical.choose_spec (hRel v).exists
  let enc (v : {v : LongInjectiveNeighbour G u // R v}) : ↥Hit := by
    have hEdges := JSP960.BookSingleSurvival.AllPairPool.face_edges_three
      (getOffer v) u.val x.val v.val.val x.property.1.symm v.val.property.1 v.property.1 (hGet v).2
    refine ⟨getOffer v,mem_filter.mpr ⟨(hGet v).1,?_⟩⟩
    apply List.mem_toFinset.mp
    change edge u.val x.val∈faceEdges (getOffer v)
    rw [hEdges]
    simp
  have hInj : Function.Injective enc := by
    intro a b hab
    have hF : ({u.val,x.val,a.val.val}:Finset ℕ)={u.val,x.val,b.val.val} :=
      (hGet a).2.symm.trans ((congrArg faceVerts (congrArg Subtype.val hab)).trans (hGet b).2)
    have hM : a.val.val∈({u.val,x.val,b.val.val}:Finset ℕ) := hF ▸ (by simp)
    simp only [mem_insert,mem_singleton] at hM
    have hV : a.val.val=b.val.val := (hM.resolve_left a.val.property.1).resolve_left a.property.1
    exact Subtype.ext (Subtype.ext hV)
  have hSurj : Function.Surjective enc := by
    intro t
    obtain ⟨ht,hSp⟩ := mem_filter.mp t.property
    let v := degreeGateThird (edge u.val x.val) t.val
    have hD := degree_gate_third_desc (edge u.val x.val) t.val hSp
    have hF := off_faceVerts_eq_endpoints_third t.val (edge u.val x.val) hSp
    have hSet : faceVerts t.val={u.val,x.val,v} ∧ v≠u.val ∧ v≠x.val := by
      rcases le_total u.val x.val with H|H
      · rw [edge_of_le H] at hD hF
        unfold v
        rw [edge_of_le H]
        exact ⟨hF,hD.1,hD.2.1⟩
      · rw [edge_comm u.val x.val,edge_of_le H] at hD hF
        unfold v
        rw [edge_comm u.val x.val,edge_of_le H]
        refine ⟨?_,hD.2.1,hD.1⟩
        rw [hF]
        ext z
        simp [or_comm,or_assoc,or_left_comm]
    have hEdges := JSP960.BookSingleSurvival.AllPairPool.face_edges_three t.val u.val x.val v
      x.property.1.symm hSet.2.1 hSet.2.2 hSet.1
    have hLive (e : Edge) (he : e∈({edge u.val x.val,edge u.val v,edge x.val v}:Finset Edge)) : e∈G :=
      longInjective_true_offer_edge_live N G t.val ht e
        (List.mem_toFinset.mp (show e∈faceEdges t.val from hEdges.symm ▸ he))
    let y : {v : LongInjectiveNeighbour G u // R v} :=
      ⟨⟨v,hSet.2.1,hLive _ (by simp)⟩,hSet.2.2,hLive _ (by simp)⟩
    refine ⟨y,Subtype.ext ?_⟩
    exact offer_eq_of_verts_eq ((hGet y).2.trans hSet.1.symm)
  have hCard : Fintype.card {v : LongInjectiveNeighbour G u // R v}=Hit.card := by
    rw [Fintype.card_congr (Equiv.ofBijective enc ⟨hInj,hSurj⟩),Fintype.card_coe]
  have hEntry (v : LongInjectiveNeighbour G u) :
      effectivePhysicalLink G u D (E x) (E v)=if R v then D⁻¹ else 0 := by
    change (if offEndpoint u.val (edge u.val x.val)≠offEndpoint u.val (edge u.val v.val) ∧
      edge (offEndpoint u.val (edge u.val x.val)) (offEndpoint u.val (edge u.val v.val))∈G.toFinset
      then D⁻¹ else 0)=_
    simp [offEndpoint_of_spoke _ _ x.property.1.symm,offEndpoint_of_spoke _ _ v.property.1.symm,
      R,ne_comm]
  have hReindex := Fintype.sum_equiv E
    (fun v=>effectivePhysicalLink G u D (E x) (E v))
    (fun j=>effectivePhysicalLink G u D (E x) j) (fun _=>rfl)
  rw [←hReindex]
  simp_rw [hEntry]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←Fintype.card_subtype,hCard]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
