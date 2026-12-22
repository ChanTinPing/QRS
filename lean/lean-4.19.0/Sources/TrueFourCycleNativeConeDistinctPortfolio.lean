module

public import TrueFourCycleNativeConeJobGeometry
public import TrueFourCycleNativeDistinctPaidMarks
@[expose] public section

/-! The old/late open-cone portfolio with distinct paid raw triangle
types. No clock is paid twice, even when opposite directions
swap at distance two. Every paid index remains in the old union. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C J : Type*} [Fintype J] [LinearOrder J]
variable {g : Graph} {os : List Offer} {L : ℕ}

theorem cone_nonfinal_ordinal_has_its_shift
    (dir : Bool) (ord : List (Fin L))
    (hCh : ord.IsChain (fun a b=>if dir then b.val=a.val+1 else a.val=b.val+1))
    {i : Fin L} (hi : i∈ord.dropLast) :
    ∃ k∈ord,(k.val : ℤ)=coneIncomingMarkIndex dir i := by
  induction ord with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b bs =>
      obtain ⟨hAB,hTail⟩ := List.isChain_cons_cons.mp hCh
      simp only [List.dropLast_cons_cons,List.mem_cons] at hi
      rcases hi with rfl|hI
      · refine ⟨b,by simp,?_⟩
        cases dir <;> simp only [coneIncomingMarkIndex,Bool.false_eq_true,ite_true,ite_false] at hAB ⊢ <;> omega
      · obtain ⟨k,hK,hEq⟩ := ih hTail hI
        exact ⟨k,List.mem_cons_of_mem _ hK,hEq⟩

theorem actual_paying_cone_gate_has_shifted_index
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (dir : Bool) {c : C} {o : O} (ho : o∈P.catalog c)
    (i k : Fin L) (hK : P.kind o=τ k) (hP : (P.data c).parent=some (τ i))
    (hF : (P.data c).focus=coneIncomingCharge v vs dir i) :
    (k.val : ℤ)=coneIncomingMarkIndex dir i := by
  have hQ : (P.data c).focus⊆coneIncomingCharge v vs dir i := hF ▸ Finset.Subset.rfl
  cases dir
  · have h := (native_cone_next_gate_backward P v vs hv τ hτ ho i k hP hK hQ).1
    simp only [coneIncomingMarkIndex,Bool.false_eq_true,ite_false]
    omega
  · have h := (native_cone_next_gate_forward P v vs hv τ hτ ho i k hP hK hQ).1
    simp only [coneIncomingMarkIndex,ite_true]
    omega

set_option maxHeartbeats 2700000 in
theorem actual_clean_open_cone_distinct_old_late_portfolio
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
    ∃ (W old skipped : Finset (Fin L)) (pick : old→J) (mark : old→Fin L),
      old⊆W ∧ W\old⊆skipped ∧ skipped.card≤9*Fintype.card J+2 ∧
      (∀ i, mark i∈W) ∧ Function.Injective (fun i=>τ (mark i)) ∧
      (∀ i : old,∃ c o, Action.invoke c o∈parts (pick i) ∧ P.kind o=τ (mark i) ∧
        (P.data c).parent=some (τ i.val) ∧
        (P.data c).focus=coneIncomingCharge v vs (dir (pick i)) i.val) ∧
      (∀ i j : old,i≠j → Disjoint (coneIncomingCharge v vs (dir (pick i)) i.val)
        (coneIncomingCharge v vs (dir (pick j)) j.val)) ∧
      (∀ i : Fin L,i∉W → i∉skipped →
        ∀ c o,Action.read c o∈xs → P.kind o≠τ i) ∧
      (∀ i : Fin L,i∉W → i∉skipped → ∀ b : Bool,
        ∀ a∈coneIncomingCharge v vs b i,∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
          ∀ c o,Action.read c o∈xs → P.kind o≠T) := by
  classical
  intro dir
  choose ord hRoute hTouched hInv using (fun j : J=>
    actual_cone_one_job_geometry P v vs hv hLength τ hτ (hChron j) hCore
      (rs j) (hInj j) (mode j) (hModes j))
  let W := Finset.univ.biUnion (fun j=>(ord j).toFinset)
  obtain ⟨old,pick,hSub,hDrop,hPaid,hDisj,hMarkInj⟩ :=
    actual_cone_repick_has_distinct_ports_and_clock_types v vs hv dir ord hRoute
  choose caller offer mark hIn hKind hPar hF using
    (fun i : old=>hInv (pick i) i.val (hPaid i))
  have hMark (i : old) : ((mark i).val : ℤ)=coneIncomingMarkIndex (dir (pick i)) i.val :=
    actual_paying_cone_gate_has_shifted_index P v vs hv τ hτ (dir (pick i))
      ((hChron (pick i)).invoked_face_known P (hIn i)).1 i.val (mark i) (hKind i) (hPar i) (hF i)
  have hMarkW (i : old) : mark i∈W := by
    obtain ⟨k,hK,hIdx⟩ := cone_nonfinal_ordinal_has_its_shift (dir (pick i)) (ord (pick i))
      (hRoute (pick i)) (hPaid i)
    have hEq : mark i=k := Fin.ext (by have := hMark i; omega)
    exact Finset.mem_biUnion.mpr ⟨pick i,Finset.mem_univ _,List.mem_toFinset.mpr (hEq.symm ▸ hK)⟩
  have hInjRaw : Function.Injective (fun i=>τ (mark i)) := by
    intro i j hij
    change τ (mark i)=τ (mark j) at hij
    have hIdx := congrArg (fun k : Fin L=>(k.val : ℤ)) ((coneNamedOffer_injective v vs hv τ hτ) hij)
    exact hMarkInj ((hMark i).symm.trans (hIdx.trans (hMark j)))
  let skipped := ((W\old)∪coneExteriorBorder W)∪coneExtremeGates L
  have hSkipSub : W\old⊆skipped :=
    fun i hi=>Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hBorder := union_cone_exterior_border_card dir ord hRoute
  have hCard : skipped.card≤9*Fintype.card J+2 := by
    refine (Finset.card_union_le _ _).trans ?_
    apply Nat.add_le_add _ (coneExtremeGates_card L)
    have hb := (Finset.card_union_le (W\old) (coneExteriorBorder W)).trans (Nat.add_le_add hDrop hBorder)
    omega
  have hUnt (i : Fin L) (hi : i∉W) (hSkip : i∉skipped) (b : Bool)
      (a : Edge) (ha : a∈coneIncomingCharge v vs b i) (j : J) :
      ¬oldTouchedConePort P seed {rs j} (parts j) a := by
    intro hh
    have hB : i∉coneExteriorBorder W := fun h=>hSkip (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hX : i∉coneExtremeGates L := fun h=>hSkip (Finset.mem_union_right _ h)
    rcases hTouched j a hh with he | ⟨k,hk,hK⟩
    · exact cone_interior_pair_avoids_all_initial_ports v vs hv hLength b (τ i) i hX (hτ i)
        (mode j) (he ▸ ha)
    · have hkW : k∈W := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hk⟩
      exact (Finset.disjoint_left.mp (cone_future_port_disjoint_from_all_touched v vs hv W i k b
        (dir j) hi hB hkW)) ha hK
  refine ⟨W,old,skipped,pick,mark,hSub,hSkipSub,hCard,hMarkW,hInjRaw,
    fun i=>⟨caller i,offer i,hIn i,hKind i,hPar i,hF i⟩,hDisj,?_,?_⟩
  · intro i hi hSkip c o ho heq
    obtain ⟨j,hj⟩ := hCover c o ho
    let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let B := h.birthLog P hHost hCanon S
    let F := birthLogBoundaryForest B (B.repairMarks offers)
    have hB : B.extra=∅ := (h.extraSnapshot_eq P hHost hCanon S).symm.trans hClean
    have hF : F.core=seed := birthLogBoundaryForest_of_empty_extra_core B offers hB
    obtain ⟨a,ha,hA⟩ := (P.sound c o (h.read_focus_known_at_end P ho).1).2.2
    have hE : a∈faceEdges (τ i) := heq ▸ mem_faceEdges.mpr hA
    have haSeed := hCore' i hE
    have haC := hF.symm ▸ haSeed
    have hT : oldTouchedConePort P seed {rs j} (parts j) (F.nearestCore a) :=
      actual_clean_local_prefix_lanes P hHost h hc hCanon hAll hRoots offers
        (fun T=>(hOffer T).mpr) hClean (parts j) (hParts j) (rs j) (hR j) (hLocal j) c o hj a ha
    rw [F.nearestCore_identity haC] at hT
    rw [coneFace_exact_edges v vs hv (τ i) i (hτ i)] at hE
    have hCharge : ∃ b : Bool,a∈coneIncomingCharge v vs b i := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hE
      rcases hE with rfl|rfl|rfl
      · exact ⟨false,by simp [coneIncomingCharge,coneChargeSpoke]⟩
      · exact ⟨true,by simp [coneIncomingCharge,coneChargeSpoke]⟩
      · exact ⟨true,by simp [coneIncomingCharge,coneChargeSpoke]⟩
    obtain ⟨b,hb⟩ := hCharge
    exact hUnt i hi hSkip b a hb j hT
  · intro i hW hSkip b a ha T hT haT hn c o ho
    have haSeed : a∈seed := hCore' i (coneIncomingCharge_subset_gate v vs hv b (τ i) i (hτ i) ha)
    exact actual_clean_untouched_port_unread_across_local_jobs P hHost h hc hCanon hAll hRoots
      offers hOffer hClean parts rs hParts hR hLocal hCover a haSeed (hUnt i hW hSkip b a ha)
      hT haT hn c o ho

end
end JSP960.TrueFourCycle

