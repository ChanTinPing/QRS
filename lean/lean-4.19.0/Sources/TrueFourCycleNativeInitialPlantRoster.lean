module

public import TrueFourCycleNativeInitialAcceptedPrefixAverage
public import TrueFourCycleSeedDisabledCalibration
public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! Build the actual routed-core input from the planted open link;
no assumed physical catalogue, distinct offer list or focus
of a query is necessary once this cut event is present. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {n L v a b : ℕ}

theorem cone_face_edges_inside_actual_core (x : Fin (L+1)↪ℕ) (hv : ∀ i,v≠x i)
    (i : Fin L) (U : Offer) (hU : faceVerts U={v,x i.castSucc,x i.succ}) :
    faceEdges U⊆conePathCore v x := by
  rw [coneFace_exact_edges v x hv U i hU]
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,rfl⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i.succ,Finset.mem_univ _,rfl⟩))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem anchored_initial_extra_contains_core
    (c : InitialAdditionalEdgeTemplates n L v a b) :
    conePathCore v c.1.val.val⊆initial_extra_template_edges c :=
  fun _ he=>Finset.mem_insert_of_mem (Finset.mem_union_left _ he)

structure ActualPlantedOpenLink (all : Finset Offer) (g : Graph) (T : Offer)
    (v : ℕ) (x : Fin (L+1)↪ℕ) where
  offers : Fin L→OfferType (seedDisabledCatalog all g T)
  vertices : ∀ j,faceVerts (offers j).val={v,x j.castSucc,x j.succ}
  first : HostEdge g
  last : HostEdge g
  close : HostEdge g
  first_eq : first.val=coneSpoke v x 0
  last_eq : last.val=coneSpoke v x (Fin.last L)
  close_eq : close.val=conePathClosure x

def ActualPlantedOpenLink.ban {all : Finset Offer} {g : Graph} {T : Offer} {x : Fin (L+1)↪ℕ}
    (A : ActualPlantedOpenLink all g T v x) : Finset Offer :=
  Finset.univ.image (fun j=>(A.offers j).val)

theorem ActualPlantedOpenLink.mem_ban {all : Finset Offer} {g : Graph} {T : Offer} {x : Fin (L+1)↪ℕ}
    (A : ActualPlantedOpenLink all g T v x) (U : Offer) :
    U∈A.ban ↔ ∃ j,(A.offers j).val=U := by
  simp [ActualPlantedOpenLink.ban]

set_option maxHeartbeats 1800000 in
def actual_planted_open_link
    {α : ℝ} {T : Offer} {g : Graph} {all : Finset Offer} (G : NativeTerminalEndpoint n α all g)
    (c : InitialAdditionalEdgeTemplates n L v a b) (hLength : 2≤L)
    (hSeed : faceEdges T=conePathSeed v c.1.val.val)
    (hSupport : initial_extra_template_edges c⊆g.toFinset) :
    ActualPlantedOpenLink all g T v c.1.val.val := by
  classical
  let x := c.1.val.val
  have hv : ∀ i,v≠x i := c.1.property
  have hLive : conePathCore v x⊆g.toFinset := (anchored_initial_extra_contains_core c).trans hSupport
  have hSpoke (i : Fin (L+1)) : coneSpoke v x i∈conePathSpokes v x := by
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hClose : conePathClosure x∈conePathCore v x := Finset.mem_insert_self _ _
  have hNot (U : Offer) (j : Fin L) (hU : faceVerts U={v,x j.castSucc,x j.succ}) :
      U≠T := by
    intro h
    have hx : conePathClosure x∈faceEdges U := by
      rw [h,hSeed]
      exact Finset.mem_insert_self _ _
    rw [coneFace_exact_edges v x hv U j hU] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h
    · exact conePathClosure_not_spoke v x hv (h ▸ hSpoke j.castSucc)
    · exact conePathClosure_not_spoke v x hv (h ▸ hSpoke j.succ)
    · exact conePathClosure_not_rim x hLength (Finset.mem_image.mpr
        ⟨j,Finset.mem_univ _,h.symm⟩)
  have hEx (j : Fin L) :
      ∃ U : OfferType (seedDisabledCatalog all g T),faceVerts U.val={v,x j.castSucc,x j.succ} := by
    obtain ⟨U,hU⟩ := offer_exists_on_three v (x j.castSucc) (x j.succ) (hv _) (hv _).symm
      (fun he=>by
        have hh := congrArg Fin.val (x.injective he)
        simp at hh)
    have hu : Eligible g U := by
      rw [eligible_iff_edges]
      intro e he
      exact List.mem_toFinset.mp (hLive (cone_face_edges_inside_actual_core x hv j U hU
        (mem_faceEdges.mpr he)))
    have hUM : U∈seedDisabledCatalog all g T := (mem_trim_iff _ _ _).mpr
      ⟨List.mem_toFinset.mp (G.full_pool U hu),by simpa using hNot U j hU⟩
    exact ⟨⟨U,List.mem_toFinset.mpr hUM⟩,hU⟩
  exact ⟨fun j=>(hEx j).choose,fun j=>(hEx j).choose_spec,
    ⟨coneSpoke v x 0,hLive (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hSpoke 0)))⟩,
    ⟨coneSpoke v x (Fin.last L),hLive (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (hSpoke (Fin.last L))))⟩,
    ⟨conePathClosure x,hLive hClose⟩,rfl,rfl,rfl⟩

end
end JSP960.TrueFourCycle
