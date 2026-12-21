module

public import TrueFourCycleNativeConeJobGeometry
@[expose] public section

/-! A single actual open-core stopped portfolio supplies both halves
of the old/late split. Every retained old port comes with a genuine
invocation in one declared job. Every retained late port has no
physically read incident off-core type in any of the jobs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C J : Type*} [Fintype J] [LinearOrder J]
variable {g : Graph} {os : List Offer} {L : ℕ}

set_option maxHeartbeats 2100000 in
theorem actual_clean_open_cone_old_late_portfolio
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (hCore' : ∀ j,faceEdges (τ j)⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T,T∈offers↔T∈os)
    (hClean : extraSnapshot P seed seen xs=∅)
    (parts : J→List (Action C O)) (rs : J→C) (hParts : ∀ j,parts j⊆xs)
    (hR : ∀ j,(P.data (rs j)).focus⊆seed)
    (hLocal : ∀ j,Causal P.next ({rs j},∅) (parts j))
    (hChron : ∀ j,Chronology P seen (parts j))
    (hCover : ∀ c o,Action.read c o∈xs → ∃ j,Action.read c o∈parts j)
    (mode : J→Option Bool)
    (hModes : ∀ j,(P.data (rs j)).focus⊆{coneInitialPort v vs (mode j)})
    (hInj : ∀ j,∀ a∈P.catalog (rs j),∀ b∈P.catalog (rs j),P.kind a=P.kind b→a=b) :
    let dir := fun j=>(mode j).getD false
    ∃ (W old skipped : Finset (Fin L)) (pick : old→J),
      old⊆W ∧ W\old⊆skipped ∧ skipped.card≤5*Fintype.card J+2 ∧
      (∀ i : old,∃ c o k, Action.invoke c o∈parts (pick i) ∧ P.kind o=τ k ∧
        (P.data c).parent=some (τ i.val) ∧
        (P.data c).focus=coneIncomingCharge v vs (dir (pick i)) i.val) ∧
      (∀ i j : old,i≠j → Disjoint (coneIncomingCharge v vs (dir (pick i)) i.val)
        (coneIncomingCharge v vs (dir (pick j)) j.val)) ∧
      (∀ i : Fin L,i∉W → i∉skipped → ∀ b : Bool,
        ∀ a∈coneIncomingCharge v vs b i,∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
          ∀ c o,Action.read c o∈xs → P.kind o≠T) := by
  classical
  intro dir
  choose ord hRoute hTouched hInv using (fun j : J=>
    actual_cone_one_job_geometry P v vs hv hLength τ hτ (hChron j) hCore
      (rs j) (hInj j) (mode j) (hModes j))
  let W := Finset.univ.biUnion (fun j=>(ord j).toFinset)
  obtain ⟨old,pick,hSk,hPaid,hDisj,hAvoid⟩ := joint_cone_old_new_port_budget v vs hv dir ord hRoute
  let skipped := ((W\old)∪coneExteriorBorder W)∪coneExtremeGates L
  have hSub : old⊆W := by
    intro i hi
    let u : old := ⟨i,hi⟩
    have hs : i∈ord (pick u) := (List.dropLast_sublist (ord (pick u))).subset (hPaid u)
    exact Finset.mem_biUnion.mpr ⟨pick u,Finset.mem_univ _,List.mem_toFinset.mpr hs⟩
  have hSkipSub : W\old⊆skipped :=
    fun i hi=>Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hCard : skipped.card≤5*Fintype.card J+2 := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hSk (coneExtremeGates_card L))
  refine ⟨W,old,skipped,pick,hSub,hSkipSub,hCard,fun i=>hInv (pick i) _ (hPaid i),hDisj,?_⟩
  intro i hW hSkip b a ha T hT haT hn c o ho
  have hB : i∉coneExteriorBorder W := fun hh=>hSkip (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have hX : i∉coneExtremeGates L := fun hh=>hSkip (Finset.mem_union_right _ hh)
  have haSeed : a∈seed := hCore' i (coneIncomingCharge_subset_gate v vs hv b (τ i) i (hτ i) ha)
  have hUnt (j : J) : ¬oldTouchedConePort P seed {rs j} (parts j) a := by
    intro hh
    rcases hTouched j a hh with he | ⟨k,hk,hK⟩
    · exact cone_interior_pair_avoids_all_initial_ports v vs hv hLength b (τ i) i hX (hτ i)
        (mode j) (he ▸ ha)
    · exact (Finset.disjoint_left.mp (hAvoid i hW hB j k hk b)) ha hK
  exact actual_clean_untouched_port_unread_across_local_jobs P hHost h hc hCanon hAll hRoots
    offers hOffer hClean parts rs hParts hR hLocal hCover a haSeed hUnt hT haT hn c o ho

end
end JSP960.TrueFourCycle

