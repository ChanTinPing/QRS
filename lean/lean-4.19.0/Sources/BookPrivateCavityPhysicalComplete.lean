module

public import BookPrivateCavityBFLTriangleSharedCut
public import RemovalTerminalLawEarlyTrackingBFLRoleQInitial
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable local instance : DecidableEq Offer := Classical.decEq _

def physicalCompleteEdges (N : ℕ) : Finset Edge :=
  ((Finset.range N) ×ˢ (Finset.range N)).filter fun e => e.1 < e.2

noncomputable def physicalCompleteGraph (N : ℕ) : Graph := (physicalCompleteEdges N).toList

theorem mem_physicalCompleteEdges {N : ℕ} {e : Edge} :
    e∈physicalCompleteEdges N ↔ e.1<e.2 ∧ e.2<N := by
  simp only [physicalCompleteEdges,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

theorem physicalCompleteEdges_card (N : ℕ) : (physicalCompleteEdges N).card=N.choose 2 := by
  calc
    _ = ((Finset.range N).powersetCard 2).card := by
      classical
      refine Finset.card_bij (fun e _ => {e.1,e.2}) ?_ ?_ ?_
      · intro e he
        have hh := mem_physicalCompleteEdges.mp he
        rw [Finset.mem_powersetCard, Finset.card_pair hh.1.ne]
        refine ⟨?_,rfl⟩
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl|rfl <;> omega
      · intro e he f hf h
        change ({e.1,e.2}:Finset ℕ)={f.1,f.2} at h
        have he' := mem_physicalCompleteEdges.mp he
        have hf' := mem_physicalCompleteEdges.mp hf
        have h₁ : e.1=f.1 ∨ e.1=f.2 := by
          have hh : e.1∈({f.1,f.2}:Finset ℕ) := by rw [←h]; simp
          simpa using hh
        have h₂ : e.2=f.1 ∨ e.2=f.2 := by
          have hh : e.2∈({f.1,f.2}:Finset ℕ) := by rw [←h]; simp
          simpa using hh
        exact Prod.ext (by omega) (by omega)
      · intro b hb
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hb
        obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
        have hx : x<N := Finset.mem_range.mp (hsub (by simp))
        have hy : y<N := Finset.mem_range.mp (hsub (by simp))
        by_cases h : x<y
        · exact ⟨(x,y),mem_physicalCompleteEdges.mpr ⟨h,hy⟩,rfl⟩
        · refine ⟨(y,x),mem_physicalCompleteEdges.mpr ⟨by omega,hx⟩,?_⟩
          ext a
          simp [or_comm]
    _ = _ := by simp [Finset.card_powersetCard]

theorem physicalCompleteGraph_labels (N : ℕ) {e : Edge} (he : e∈physicalCompleteGraph N) :
    e.1<e.2 ∧ e.2<N := mem_physicalCompleteEdges.mp (Finset.mem_toList.mp he)

theorem physicalCompleteGraph_pair (N : ℕ) (i j : Fin N) (hij : i≠j) :
    canonicalEdge i.val j.val∈physicalCompleteGraph N := by
  apply Finset.mem_toList.mpr
  apply mem_physicalCompleteEdges.mpr
  have hNe : i.val≠j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · simp [canonicalEdge,min_eq_left h,max_eq_right h,hj]
    omega
  · have hh : j.val ≤ i.val := by omega
    simp [canonicalEdge,min_eq_right hh,max_eq_left hh,hi]
    omega

def physicalCompleteTriple (N : ℕ) : Finset (Fin N×Fin N×Fin N) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

def completeTripleOffer {N : ℕ} (t : {t // t∈physicalCompleteTriple N}) : Offer :=
  ⟨t.1.1.val,t.1.2.1.val,t.1.2.2.val,
    (Finset.mem_filter.mp t.2).2.1,(Finset.mem_filter.mp t.2).2.2⟩

noncomputable def physicalCompleteOffers (N : ℕ) : Finset Offer :=
  (physicalCompleteTriple N).attach.image completeTripleOffer

theorem mem_physicalCompleteOffers {N : ℕ} {t : Offer} :
    t∈physicalCompleteOffers N ↔ faceVerts t⊆Finset.range N := by
  classical
  constructor
  · intro h
    obtain ⟨y,-,rfl⟩ := Finset.mem_image.mp h
    intro v hv
    simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hv
    rw [Finset.mem_range]
    rcases hv with rfl|rfl|rfl
    · exact y.1.1.isLt
    · exact y.1.2.1.isLt
    · exact y.1.2.2.isLt
  · intro h
    have ha : t.a<N := Finset.mem_range.mp (h (by simp [faceVerts]))
    have hb : t.b<N := Finset.mem_range.mp (h (by simp [faceVerts]))
    have hc : t.c<N := Finset.mem_range.mp (h (by simp [faceVerts]))
    let y : Fin N×Fin N×Fin N := (⟨t.a,ha⟩,⟨t.b,hb⟩,⟨t.c,hc⟩)
    have hy : y∈physicalCompleteTriple N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.ab,t.bc⟩
    exact Finset.mem_image.mpr ⟨⟨y,hy⟩,by simp,by cases t; rfl⟩

theorem physicalCompleteOffers_card_le (N : ℕ) : (physicalCompleteOffers N).card≤N^3 := by
  classical
  unfold physicalCompleteOffers
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  ring

noncomputable def physicalCompleteTrackingState (N : ℕ) : TrackingState :=
  ⟨physicalCompleteGraph N,0,fun _ => 0,fun _ => 0⟩

theorem physicalComplete_initial_triangles (N : ℕ) (hN : 2≤N) :
    ((liveProposals (physicalCompleteOffers N) (physicalCompleteTrackingState N).graph).card:ℝ)=
      (N.choose 2:ℝ)*((N:ℝ)-2)/3 := by
  have h := bflRole_initial_triangle_count N (physicalCompleteGraph N) (physicalCompleteOffers N)
    (fun _ => mem_physicalCompleteOffers) (fun _ => physicalCompleteGraph_labels N)
    (physicalCompleteGraph_pair N)
  change ((liveProposals (physicalCompleteOffers N) (physicalCompleteGraph N)).card:ℝ)=_
  rw [physicalCompleteGraph,Finset.toList_toFinset,physicalCompleteEdges_card] at h
  have hh : ((liveProposals (physicalCompleteOffers N) (physicalCompleteGraph N)).card:ℝ)*3
      =(N.choose 2:ℝ)*((N:ℝ)-2) := by
    change ((liveProposals (physicalCompleteOffers N) (physicalCompleteEdges N).toList).card:ℝ)*3=_
    have Hsub : ((N-2:ℕ):ℝ)=(N:ℝ)-2 := by norm_cast
    rw [←Hsub]
    exact_mod_cast h
  linarith only [hh]

end JSP960.BookPrivateCavity

