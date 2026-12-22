module

public import TrueFourCycleNativeMaximalPrefixInterval
public import TrueFourCycleNativeUntouchedCorePort
@[expose] public section

/-! Reroot a clean local job at its first named invocation.
The first eager candidate on an endpoint does not constitute a
visited stage. A passive closure-root job has no named child at all. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem NamedPrefixReach.reroot_at_first_invoked_named
    {P : Presentation O C g os} {seed : Finset Edge}
    {xs : List (Action C O)} {r c : C}
    (hc : NamedPrefixReach P seed ({r} : Set C) xs c) :
    c=r ∨ ∃ o,Action.invoke r o∈xs ∧ faceEdges (P.kind o)⊆seed ∧
      NamedPrefixReach P seed {P.next o} xs c := by
  induction hc with
  | @root c h => exact Or.inl h
  | @next c o _ hi hn ih =>
    rcases ih with rfl|⟨a,ha,hn',hr⟩
    · exact Or.inr ⟨o,hi,hn,.root rfl⟩
    · exact Or.inr ⟨a,ha,hn',.next hr hi hn⟩

theorem left_cone_endpoint_gate
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {c : C} {o : O} (ho : o∈P.catalog c) (j : Fin L)
    (hP : P.kind o=τ j) (hFocus : (P.data c).focus⊆{coneSpoke v vs 0}) :
    j.val=0 ∧ (P.data (P.next o)).focus=coneIncomingCharge v vs true j := by
  classical
  obtain ⟨e,he,hE⟩ := (P.sound c o ho).2.2
  have hS : e=coneSpoke v vs 0 := Finset.mem_singleton.mp (hFocus he)
  have hE' : coneSpoke v vs 0∈faceEdges (τ j) := hS ▸ hP ▸ mem_faceEdges.mpr hE
  have hJ := (coneSpoke_incident_gate_iff v vs hv (τ j) 0 j (hτ j)).mp hE'
  have hLeft : (0 : Fin (L+1))=j.castSucc := by
    refine hJ.resolve_right ?_
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_zero,Fin.val_succ] at h'
    omega
  have hVal : j.val=0 := (congrArg Fin.val hLeft).symm
  have hPresent : (P.data c).focus={coneSpoke v vs j.castSucc} := by
    have hOne : coneSpoke v vs j.castSucc∈(P.data c).focus := hLeft ▸ hS ▸ he
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hOne)
    rw [←hLeft]; exact hFocus
  refine ⟨hVal,?_⟩
  rw [P.childFocus c o ho,hP]
  change faceEdges (τ j) \ (P.data c).focus = _
  rw [coneFace_exact_edges v vs hv _ j (hτ j),hPresent]
  have hNe : coneSpoke v vs j.succ ≠ coneSpoke v vs j.castSucc := by
    intro h
    have h' := congrArg Fin.val ((coneSpoke_injective v vs hv) h)
    simp only [Fin.val_succ,Fin.val_castSucc] at h'
    omega
  ext e'
  simp only [coneIncomingCharge,coneChargeSpoke,ite_true,Finset.mem_sdiff,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hN⟩
    exact h.resolve_left hN
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (Or.inl rfl),hNe⟩
    · exact ⟨Or.inr (Or.inr rfl),(coneSpoke_ne_coneRim v vs hv _ _).symm⟩

theorem right_cone_endpoint_gate
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {c : C} {o : O} (ho : o∈P.catalog c) (j : Fin L)
    (hP : P.kind o=τ j) (hFocus : (P.data c).focus⊆{coneSpoke v vs (Fin.last L)}) :
    j.val+1=L ∧ (P.data (P.next o)).focus=coneIncomingCharge v vs false j := by
  classical
  obtain ⟨e,he,hE⟩ := (P.sound c o ho).2.2
  have hS : e=coneSpoke v vs (Fin.last L) := Finset.mem_singleton.mp (hFocus he)
  have hE' : coneSpoke v vs (Fin.last L)∈faceEdges (τ j) := hS ▸ hP ▸ mem_faceEdges.mpr hE
  have hJ := (coneSpoke_incident_gate_iff v vs hv (τ j) (Fin.last L) j (hτ j)).mp hE'
  have hRight : Fin.last L=j.succ := by
    refine hJ.resolve_left ?_
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_castSucc] at h'
    omega
  have hVal : j.val+1=L := (congrArg Fin.val hRight).symm
  have hPresent : (P.data c).focus={coneSpoke v vs j.succ} := by
    have hOne : coneSpoke v vs j.succ∈(P.data c).focus := hRight ▸ hS ▸ he
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hOne)
    rw [←hRight]; exact hFocus
  refine ⟨hVal,?_⟩
  rw [P.childFocus c o ho,hP]
  change faceEdges (τ j) \ (P.data c).focus = _
  rw [coneFace_exact_edges v vs hv _ j (hτ j),hPresent]
  have hNe : coneSpoke v vs j.castSucc ≠ coneSpoke v vs j.succ := by
    intro h
    have h' := congrArg Fin.val ((coneSpoke_injective v vs hv) h)
    simp only [Fin.val_succ,Fin.val_castSucc] at h'
    omega
  ext e'
  simp only [coneIncomingCharge,coneChargeSpoke,Bool.false_eq_true,ite_false,Finset.mem_sdiff,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hN⟩
    rcases h with h|h|h
    · exact Or.inl h
    · exact (hN h).elim
    · exact Or.inr h
  · rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,hNe⟩
    · exact ⟨Or.inr (Or.inr rfl),(coneSpoke_ne_coneRim v vs hv _ _).symm⟩

theorem cone_closure_not_in_named_gate
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (T : Offer) (i : Fin L) (hT : faceVerts T={v,vs i.castSucc,vs i.succ}) :
    conePathClosure vs∉faceEdges T := by
  classical
  rw [coneFace_exact_edges v vs hv T i hT]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  intro h
  rcases h with h|h|h
  · rcases edge_eq_iff.mp h with h|h
    · exact hv _ h.1.symm
    · exact hv _ h.2.symm
  · rcases edge_eq_iff.mp h with h|h
    · exact hv _ h.1.symm
    · exact hv _ h.2.symm
  · rcases edge_eq_iff.mp h with h|h
    · have h₁ := congrArg Fin.val (vs.injective h.1)
      have h₂ := congrArg Fin.val (vs.injective h.2)
      simp only [Fin.val_zero,Fin.val_castSucc,Fin.val_last,Fin.val_succ] at h₁ h₂
      omega
    · have h' := congrArg Fin.val (vs.injective h.1)
      simp only [Fin.val_zero,Fin.val_succ] at h'
      omega

theorem actual_passive_closure_prefix_has_only_its_root_port
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (hL : 2≤L) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (hCh : Chronology P seen xs) (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (r : C) (hFocus : (P.data r).focus⊆{conePathClosure vs})
    {a : Edge} (ha : oldTouchedConePort P seed {r} xs a) : a=conePathClosure vs := by
  obtain ⟨c,hC,hA⟩ := ha
  rcases hC.reroot_at_first_invoked_named with rfl|⟨o,hi,hn,_⟩
  · exact Finset.mem_singleton.mp (hFocus hA)
  · have ho := (hCh.invoked_face_known P hi).1
    have hS := P.sound r o ho
    obtain ⟨j,hj⟩ := hCore _ hS.1 hn
    obtain ⟨e,he,heT⟩ := hS.2.2
    have heq : e=conePathClosure vs := Finset.mem_singleton.mp (hFocus he)
    exact (cone_closure_not_in_named_gate v vs hv hL _ j (hj ▸ hτ j) (heq ▸ mem_faceEdges.mpr heT)).elim

theorem actual_cone_endpoint_has_witnessed_port_interval
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (hCh : Chronology P seen xs) (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (r : C) (hInj : ∀ a∈P.catalog r,∀ b∈P.catalog r,P.kind a=P.kind b→a=b)
    (hFocus : (P.data r).focus⊆{coneSpoke v vs (if dir then 0 else Fin.last L)}) :
    (∀ a,oldTouchedConePort P seed {r} xs a → a∈(P.data r).focus) ∨
    ∃ o i c ls, Action.invoke r o∈xs ∧ P.kind o=τ i ∧
      (P.data (P.next o)).focus=coneIncomingCharge v vs dir i ∧
      recordedConeRoute P τ xs (P.next o) ls c ∧
      (i::ls.map Prod.fst).IsChain (fun a b=>if dir then b.val=a.val+1 else a.val=b.val+1) ∧
      (∀ a,oldTouchedConePort P seed {r} xs a → a∈(P.data r).focus ∨
        ∃ j∈i::ls.map Prod.fst,a∈coneIncomingCharge v vs dir j) := by
  classical
  have hAt (o : O) (ho : Action.invoke r o∈xs) (hn : faceEdges (P.kind o)⊆seed) :
      ∃ i : Fin L, P.kind o=τ i ∧ (if dir then i.val=0 else i.val+1=L) ∧
        (P.data (P.next o)).focus=coneIncomingCharge v vs dir i := by
    have hoC := (hCh.invoked_face_known P ho).1
    obtain ⟨i,hi⟩ := hCore _ (P.sound r o hoC).1 hn
    refine ⟨i,hi.symm,?_⟩
    cases dir
    · exact right_cone_endpoint_gate P v vs hv τ hτ hoC i hi.symm hFocus
    · exact left_cone_endpoint_gate P v vs hv τ hτ hoC i hi.symm hFocus
  by_cases hE : ∃ o,Action.invoke r o∈xs ∧ faceEdges (P.kind o)⊆seed
  · obtain ⟨o,ho,hn⟩ := hE
    obtain ⟨i,hi,hIdx,hF⟩ := hAt o ho hn
    have hPar := (P.childParent r o (hCh.invoked_face_known P ho).1).trans (congrArg some hi)
    obtain ⟨c,ls,hRoute,hChain,hCover⟩ :=
      actual_directed_prefix_has_maximal_witnessed_port_interval P dir v vs hv τ hτ hCh hCore
        (P.next o) i hPar (by rw [hF])
    refine Or.inr ⟨o,i,c,ls,ho,hi,hF,hRoute,hChain,?_⟩
    rintro a ⟨d,hD,ha⟩
    rcases hD.reroot_at_first_invoked_named with rfl|⟨o',ho',hn',hNew⟩
    · exact Or.inl ha
    · obtain ⟨i',hi',hIdx',_⟩ := hAt o' ho' hn'
      have hIi : i'=i := by
        apply Fin.ext
        cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] at hIdx hIdx' <;> omega
      have hOO : o'=o := hInj _ (hCh.invoked_face_known P ho').1 _
        (hCh.invoked_face_known P ho).1 (hi'.trans (hIi ▸ hi.symm))
      subst o'
      exact Or.inr (hCover _ ⟨d,hNew,ha⟩)
  · refine Or.inl ?_
    rintro a ⟨c,hC,ha⟩
    rcases hC.reroot_at_first_invoked_named with rfl|⟨o,ho,hn,_⟩
    · exact ha
    · exact (hE ⟨o,ho,hn⟩).elim

end
end JSP960.TrueFourCycle

