module

public import TrueFourCycleLongInjectiveActualLocalNoCone
public import BookPrivateCavitySameMStaticTrueDegreeGateForkTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_same_anchor_edge_injective (u : ℕ) :
    Function.Injective (edge u) := by
  intro x y h
  rcases edge_eq_iff.mp h with h|h
  · exact h.2
  · exact h.2.trans h.1

theorem longInjective_distinct_heads_of_protected_arms
    (u x y : ℕ) (as bs : List ℕ) (A B : DegreeGateWord) (t : Offer)
    (old : Finset ℕ) (hx : x∈old) (hy : y∈old)
    (hU : ∀ v∈x::as,v≠u) (_hV : ∀ v∈y::bs,v≠u)
    (hOld : longInjectiveProtectedArms old as bs) (hLen : 2≤as.length+bs.length)
    (hA : longInjectiveArmRead u x as A) (hB : longInjectiveArmRead u y bs B) :
    let W := (t,edge u x)::A
    let V := (t,edge u y)::B
    W≠V ∧ ∀ i,DegreeGateSharedIndex W V i↔i<1 := by
  intro W V
  have hDifferent : W≠V := by
    intro h
    obtain ⟨hE,hTail⟩ := List.cons.inj h
    have hxy := longInjective_same_anchor_edge_injective u (congrArg Prod.snd hE)
    subst y
    subst B
    have hLists := longInjective_arm_vertices_injective u x A as bs hA hB
    subst bs
    cases as with
    | nil => simp at hLen
    | cons a as => exact List.disjoint_left.mp hOld.2.2.2.2 (show a∈a::as by simp) (by simp)
  have hNo : ¬DegreeGateSharedIndex W V 1 := by
    rintro ⟨hW,hV',hEq⟩
    cases A with
    | nil => exact (Nat.lt_irrefl 1 hW).elim
    | cons z A =>
      cases B with
      | nil => exact (Nat.lt_irrefl 1 hV').elim
      | cons z' B =>
        obtain ⟨q,c⟩ := z
        obtain ⟨q',c'⟩ := z'
        cases as with
        | nil => exact False.elim hA
        | cons a as =>
          cases bs with
          | nil => exact False.elim hB
          | cons b bs =>
            have hFirst : (t,edge u x)=(t,edge u y) := by
              have H := congrArg Prod.fst hEq
              change [(t,edge u x)]=[(t,edge u y)] at H
              exact (List.cons.inj H).1
            have hQ : q=q' := congrArg Prod.snd hEq
            have hxy := longInjective_same_anchor_edge_injective u (congrArg Prod.snd hFirst)
            subst y
            have hF : ({u,x,a}:Finset ℕ)={u,x,b} := hA.1.symm.trans (hQ.symm ▸ hB.1)
            have hM : a∈({u,x,b}:Finset ℕ) := by rw [←hF];simp
            simp only [mem_insert,mem_singleton] at hM
            rcases hM with h|h|h
            · exact hU a (by simp) h
            · exact hOld.2.2.1 a (by simp) (h.symm ▸ hx)
            · exact List.disjoint_left.mp hOld.2.2.2.2 (show a∈a::as by simp)
                (show a∈b::bs by simp [h])
  refine ⟨hDifferent,fun i=>⟨?_,?_⟩⟩
  · intro hi
    by_contra H
    have H' : 1 ≤ i := by omega
    rcases eq_or_lt_of_le H' with rfl|h
    · exact hNo hi
    · exact hNo (degree_gate_shared_index_mono _ _ _ _ h hi)
  · intro hi
    have hzero : i=0 := by omega
    subst i
    exact ⟨by simp [W],by simp [V],rfl⟩

/-- A reconstructed seam yields a genuine c8-compatible clean
local port at this physical pivot, with its original two terminal
marks and one shared positive occurrence. This is the forward map;
the reverse requires exposing the common anchor from clean raw ports. -/
theorem longInjective_path_yields_actual_clean_port
    (N d : ℕ) (G : Graph) (e : Edge) (u x y : ℕ)
    (as bs : List ℕ) (A B : DegreeGateWord) (t τ : Offer) (old : Finset ℕ)
    (hRoot : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hType : t∈liveProposals (physicalCompleteOffers N) G) (he : e∈t.edges)
    (hxC : edge u x∈degreeGateFirstChildren e t)
    (hyC : edge u y∈degreeGateFirstChildren e t)
    (hu : u∈faceVerts t) (hx_t : x∈faceVerts t) (hy_t : y∈faceVerts t)
    (htOld : faceVerts t⊆old)
    (hU : ∀ z∈x::as,z≠u) (hV : ∀ z∈y::bs,z≠u)
    (hOld : longInjectiveProtectedArms old as bs)
    (hLen : 2≤as.length+bs.length)
    (hRA : longInjectiveArmRead u x as A) (hRB : longInjectiveArmRead u y bs B)
    (hClose : faceVerts τ={u,longInjectiveArmEnd x as,longInjectiveArmEnd y bs})
    (hA : (A,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) (d-1)
      (edge u x) (some t))
    (hB : (B,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) (d-1)
      (edge u y) (some t)) :
    (e,((t,edge u x)::A,(t,edge u y)::B),τ)∈
      offShortCleanLocalPorts N d as.length bs.length G := by
  let T := liveProposals (physicalCompleteOffers N) G
  let W := (t,edge u x)::A
  let V := (t,edge u y)::B
  have prep (z : Edge) (C : DegreeGateWord) (hC : z∈degreeGateFirstChildren e t)
      (hR : (C,τ)∈degreeGateDirectRoster T (d-1) z (some t)) :
      ((t,z)::C,τ)∈degreeGateDirectRoster T d e none := by
    cases d with
    | zero => simp [degreeGateDirectRoster] at hR
    | succ d =>
      exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨hType,by simp,he⟩,
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z,hC,
          Finset.mem_image.mpr ⟨(C,τ),by simpa using hR,rfl⟩⟩)⟩
  have hWL : W.length=as.length+1 := by simp [W,longInjective_arm_read_length u x as A hRA]
  have hVL : V.length=bs.length+1 := by simp [V,longInjective_arm_read_length u y bs B hRB]
  obtain ⟨hNe,hCut⟩ := longInjective_distinct_heads_of_protected_arms u x y as bs A B t old
    (htOld hx_t) (htOld hy_t) hU hV hOld hLen hRA hRB
  have hSector : (e,(W,V),τ)∈degreeGateNativeMarkedSector N d (as.length+1) (bs.length+1) 1 G := by
    apply Finset.mem_biUnion.mpr
    refine ⟨e,hRoot,Finset.mem_image.mpr ⟨((W,τ),(V,τ)),?_ ,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨prep _ _ hxC hA,prep _ _ hyC hB⟩,
      fun h=>hNe (congrArg Prod.fst h),rfl,hWL,hVL,hCut⟩
  have hTypeNe : τ≠t := by
    intro h
    by_cases ha : as=[]
    · have hb : bs≠[] := by intro hh; simp [ha,hh] at hLen
      have hm : longInjectiveArmEnd y bs∈faceVerts τ := by rw [hClose];simp
      exact hOld.2.2.2.1 _ (longInjective_arm_end_mem_tail y bs hb) (htOld (h ▸ hm))
    · have hm : longInjectiveArmEnd x as∈faceVerts τ := by rw [hClose];simp
      exact hOld.2.2.1 _ (longInjective_arm_end_mem_tail x as ha) (htOld (h ▸ hm))
  have hLeft := longInjective_local_seam_absent_on_arm u x y as bs A τ old
    (htOld hx_t) (htOld hy_t) hU hV hOld hLen hRA hClose
  have hClose' : faceVerts τ={u,longInjectiveArmEnd y bs,longInjectiveArmEnd x as} := by
    rw [hClose]
    ext v
    simp [or_comm,or_left_comm,or_assoc]
  have hSwap : longInjectiveProtectedArms old bs as :=
    ⟨hOld.2.1,hOld.1,hOld.2.2.2.1,hOld.2.2.1,hOld.2.2.2.2.symm⟩
  have hRight := longInjective_local_seam_absent_on_arm u y x bs as B τ old
    (htOld hy_t) (htOld hx_t) hV hU hSwap (by omega) hRB hClose'
  obtain ⟨hNN₁,hNN₂⟩ := longInjective_original_clock_nonnested W V τ hNe
    (by simp [W,hTypeNe,hLeft]) (by simp [V,hTypeNe,hRight])
  exact Finset.mem_filter.mpr ⟨hSector,
    longInjective_actual_local_footprint_card u x y as bs A B old e t he hu hx_t hy_t htOld hOld hRA hRB,
    hNN₁,hNN₂⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
