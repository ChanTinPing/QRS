module

public import TrueFourCycleNativeTetraNamedSeed
public import BookSingleSurvivalPrefixMixture
@[expose] public section

/-! Actual accepted-step K4 drift counting. An eligible triangle
touches either zero, one, or three edges of a complete four-set.
The three-fold charge is corrected exactly, before any error
or optional-stop argument. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeTetraLiveRoster (n : ℕ) (g : Graph) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range n).powersetCard 4).filter (fun V=>tetraNamedSeed V⊆g.toFinset)

def nativeTetraKilledBy (n : ℕ) (g : Graph) (T : Offer) : Finset (Finset ℕ) := by
  classical
  exact (nativeTetraLiveRoster n g).filter (fun V=>¬Disjoint (tetraNamedSeed V) (faceEdges T))

theorem mem_remove_offer_toFinset_iff {g : Graph} (h : g.Nodup) (T : Offer) (e : Edge) :
    e∈(removeOffer g T).toFinset↔e∈g.toFinset∧e∉faceEdges T := by
  classical
  simp only [List.mem_toFinset]
  constructor
  · intro he
    exact ⟨mem_of_mem_remove he,fun hTouch=>not_mem_remove_of_touched h (mem_faceEdges.mp hTouch) he⟩
  · rintro ⟨he,hn⟩
    letI : BEq Edge := instBEqEdge_removalProcess
    letI : LawfulBEq Edge := by
      constructor
      · intro a b hab
        exact of_decide_eq_true hab
      · intro a
        exact of_decide_eq_self_eq_true a
    unfold removeOffer
    have hNot : e∉T.edges := fun h=>hn (mem_faceEdges.mpr h)
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false,not_or] at hNot
    exact (List.mem_erase_of_ne hNot.2.2).mpr
      ((List.mem_erase_of_ne hNot.2.1).mpr ((List.mem_erase_of_ne hNot.1).mpr he))

theorem native_tetra_surviving_roster_exact {g : Graph} (h : g.Nodup) (n : ℕ) (T : Offer) :
    nativeTetraLiveRoster n (removeOffer g T)=nativeTetraLiveRoster n g\nativeTetraKilledBy n g T := by
  classical
  ext V
  simp only [nativeTetraLiveRoster,nativeTetraKilledBy,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · intro hV
    have hh : tetraNamedSeed V⊆g.toFinset := fun e he=>(mem_remove_offer_toFinset_iff h T e).mp (hV.2 he) |>.1
    refine ⟨⟨hV.1,hh⟩,?_⟩
    rintro ⟨_,hTouch⟩
    obtain ⟨e,he,ht⟩ := Finset.not_disjoint_iff.mp hTouch
    exact ((mem_remove_offer_toFinset_iff h T e).mp (hV.2 he)).2 ht
  · rintro ⟨hV,hNot⟩
    refine ⟨hV.1,fun e he=>(mem_remove_offer_toFinset_iff h T e).mpr ⟨hV.2 he,?_⟩⟩
    intro ht
    exact hNot ⟨hV,Finset.not_disjoint_iff.mpr ⟨e,he,ht⟩⟩

theorem native_tetra_killed_is_card_difference {g : Graph} (h : g.Nodup) (n : ℕ) (T : Offer) :
    (nativeTetraLiveRoster n g).card-(nativeTetraLiveRoster n (removeOffer g T)).card=
      (nativeTetraKilledBy n g T).card := by
  have hs : nativeTetraKilledBy n g T⊆nativeTetraLiveRoster n g := Finset.filter_subset _ _
  rw [native_tetra_surviving_roster_exact h n T,Finset.card_sdiff hs]
  have hC : (nativeTetraKilledBy n g T).card≤(nativeTetraLiveRoster n g).card := Finset.card_le_card hs
  omega

theorem triangle_edges_subset_tetra_iff_vertices (T : Offer) (V : Finset ℕ) :
    faceEdges T⊆tetraNamedSeed V↔faceVerts T⊆V := by
  constructor
  · intro hU e he
    have hAB : (T.a,T.b)∈faceEdges T := by simp [mem_faceEdges,Offer.edges]
    have hBC : (T.b,T.c)∈faceEdges T := by simp [mem_faceEdges,Offer.edges]
    have ha := mem_tetraNamedSeed.mp (hU hAB)
    have hb := mem_tetraNamedSeed.mp (hU hBC)
    simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ha.1
    · exact ha.2.1
    · exact hb.2.1
  · intro h e he
    have hv := face_edge_endpoints he
    have hLT : e.1<e.2 := by
      rw [mem_faceEdges,Offer.edges] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      exacts [T.ab,T.bc,T.ab.trans T.bc]
    exact mem_tetraNamedSeed.mpr ⟨h hv.1,h hv.2,hLT⟩

theorem native_tetra_triangle_charge_exact (T : Offer) (V : Finset ℕ) :
    ((faceEdges T∩tetraNamedSeed V).card:ℕ)=
      (if Disjoint (tetraNamedSeed V) (faceEdges T) then 0 else 1)+
        (if faceVerts T⊆V then 2 else 0) := by
  classical
  by_cases hI : faceVerts T⊆V
  · have hSub := (triangle_edges_subset_tetra_iff_vertices T V).mpr hI
    have hNe : (faceEdges T).Nonempty := Finset.card_pos.mp (by rw [faceEdges_card]; decide)
    obtain ⟨e,he⟩ := hNe
    have hN : ¬Disjoint (tetraNamedSeed V) (faceEdges T) :=
      Finset.not_disjoint_iff.mpr ⟨e,hSub he,he⟩
    rw [Finset.inter_eq_left.mpr hSub,faceEdges_card,if_neg hN,if_pos hI]
  · rw [if_neg hI,Nat.add_zero]
    have hOne : (faceEdges T∩tetraNamedSeed V).card≤1 := by
      by_contra h
      obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.mp (lt_of_not_ge h)
      obtain ⟨heT,heS⟩ := Finset.mem_inter.mp he
      obtain ⟨hfT,hfS⟩ := Finset.mem_inter.mp hf
      rw [two_distinct_face_edges_cover_vertices heT hfT hef] at hI
      exact hI (by simpa [Finset.insert_subset_iff] using
        (show e.1∈V∧e.2∈V∧f.1∈V∧f.2∈V from
        ⟨(mem_tetraNamedSeed.mp heS).1,(mem_tetraNamedSeed.mp heS).2.1,
          (mem_tetraNamedSeed.mp hfS).1,(mem_tetraNamedSeed.mp hfS).2.1⟩))
    by_cases hD : Disjoint (tetraNamedSeed V) (faceEdges T)
    · rw [if_pos hD,Finset.disjoint_iff_inter_eq_empty.mp hD.symm,Finset.card_empty]
    · rw [if_neg hD]
      obtain ⟨e,he,hp⟩ := Finset.not_disjoint_iff.mp hD
      have hpos : 0<(faceEdges T∩tetraNamedSeed V).card :=
        Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨hp,he⟩⟩
      omega

theorem accepted_prefix_tetra_loss_mean
    (all : Finset Offer) (g : Graph) (n : ℕ) (hg : g.Nodup)
    (hChoice : (liveProposals all g).Nonempty) :
    mean (liveChoice all g) (fun u=>(((nativeTetraLiveRoster n g).card-
      (nativeTetraLiveRoster n (advance g u)).card:ℕ) : ℝ)) =
      (∑ t∈liveProposals all g,((nativeTetraKilledBy n g t).card:ℝ)) /
        (liveProposals all g).card := by
  rw [liveChoice_mean,if_pos hChoice]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  change (((nativeTetraLiveRoster n g).card-
      (nativeTetraLiveRoster n (removeOffer g T)).card:ℕ):ℝ)=_
  rw [native_tetra_killed_is_card_difference hg n T]

end
end JSP960.TrueFourCycle
