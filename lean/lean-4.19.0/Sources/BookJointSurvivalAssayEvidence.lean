module

public import BookJointSurvivalAssayNoConflict
@[expose] public section

/-! All assumptions in the finite no-conflict combiner come from
actual local forward scan, its fixed paired cutoff, and the already
established global chronological snapshot. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def AssayEvidence.of_forward {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (offers : Finset Offer) (S : PortSpec L marks) {root : C}
    {xs full : List (Action C O)} {seen : Finset ℕ}
    (hPath : xs ⊆ full) (hLocal : Chronology P seen xs) (hc : Causal P.next ({root},∅) xs)
    (hF : (P.data root).focus = S.focus)
    (hNative : NativeFocus P L offers root)
    (hMark : L.repairMarks offers ⊆ L.asResourceForest.retain marks)
    (hOut : ∀ c o, Action.read c o ∈ xs →
      outsideCanonical P L (L.asResourceForest.retain marks) c)
    (hFor : ForwardEntering P L.asResourceForest xs)
    (hRd : ∀ c o, Action.read c o ∈ xs →
      c = root ∨ OutsideCaller P L (L.asResourceForest.retain marks) c)
    (hMove : ∀ c o, Action.invoke c o ∈ xs →
      ∃ k : Fin m, faceVerts (P.kind o) = L.birthVertices k ∧
        edge (L.parent k false) (L.parent k true) ∈ (P.data c).focus ∧
        (P.data (P.next o)).focus = {L.bornEdge k false,L.bornEdge k true} ∧
        OutsideCaller P L (L.asResourceForest.retain marks) (P.next o))
    (hKillChoice : ∀ o, Action.invoke root o ∈ xs → ∀ k : Fin m,
      faceVerts (P.kind o) = L.birthVertices k →
      ∀ f, S.chosen (edge (L.parent k false) (L.parent k true)) = some f →
        ∀ b, ¬ L.sameBirth (L.bornEdge k b) f)
    (base : ℕ) (hBase : ∀ e ∈ (P.data root).focus, L.resourceRank e = base)
    (hCatalog : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p) :
    AssayEvidence P L offers marks full := by
  refine ⟨root,S,hF,xs,hPath,?_,hRd,retained_assay_ports P S root hF hc hMove hKillChoice,?_⟩
  · intro c o ho
    rcases hRd c o ho with rfl | hC
    · exact hNative
    · exact outside_native_focus P L offers hMark hC (hOut c o ho)
  · have hType (c : C) (o : O) (hcO : Action.invoke c o ∈ xs)
        (e : Edge) (he : e ∈ (P.data (P.next o)).focus) :
        L.ownsType e (P.kind o) := by
      obtain ⟨k,hK,_,hFoc,_⟩ := hMove c o hcO
      rw [hFoc] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with he | he
      · exact ⟨k,false,he,hK⟩
      · exact ⟨k,true,he,hK⟩
    intro c o d p hCO hDP e hEC hED
    have hSource := hc.all_caller_sources P
    exact forward_assay_same_focus_same_caller P L.asResourceForest root hLocal hc hFor base hBase hCatalog
      (fun c o d p hCO hDP e h1 h2 => L.ownsType_unique (hType c o hCO e h1) (hType d p hDP e h2))
      e c d (hSource.1 c o hCO) (hSource.1 d p hDP) hEC hED

theorem native_pair_root_healthy {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {root : C} {i j : Fin m} {b d : Bool} {T : Offer}
    (hF : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hP : (P.data root).parent = some T)
    (hB : faceVerts T = L.birthVertices j)
    (hStep : (L.asResourceForest.chainForest (L.repairMarks offers)).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins (L.repairMarks offers)) :
    NativeFocus P L offers root := by
  intro e he
  have hDep := (L.asResourceForest.chainUp_iff _ _ _).mp hStep.2.2
  have hCore := BirthLog.marks_in_retained_core L offers
  have hOther := L.other_spoke_not_retained (L.repairMarks offers)
    ((L.asResourceForest.mem_chainNodes_iff _ _).mp hStep.1).1 hTw
  have hNot (r : Bool) : L.bornEdge j r ∉ L.repairMarks offers := by
    by_cases hR : r = d
    · subst r
      intro hIn
      apply hDep.2
      classical
      simp only [ResourceForest.cutpoints,Finset.mem_union]
      exact Or.inl (Or.inl hIn)
    · have hEq : r = !d := by cases r <;> cases d <;> simp at hR ⊢
      exact fun hm => hOther (hEq ▸ hCore hm)
  rw [hF] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨L.bornEdge_ordinary j false,hNot false,fun _ => ⟨T,hP,j,false,rfl,hB⟩⟩
  · exact ⟨L.bornEdge_ordinary j true,hNot true,fun _ => ⟨T,hP,j,true,rfl,hB⟩⟩

theorem born_pair_rank_level {m : ℕ} (L : BirthLog m) (j : Fin m)
    {root : C} (hF : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true}) :
    ∀ e ∈ (P.data root).focus, L.resourceRank e = L.rank (L.label j) := by
  intro e he
  rw [hF] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact L.resourceRank_born j false
  · exact L.resourceRank_born j true

noncomputable def AssayEvidence.native_pair {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {root : C} {i j : Fin m} {b d : Bool} {A T₀ : Offer}
    (hF : (P.data root).focus = {L.bornEdge j false,L.bornEdge j true})
    (hP : (P.data root).parent = some T₀)
    (hB : faceVerts T₀ = L.birthVertices j)
    (hStep : (L.asResourceForest.chainForest (L.repairMarks offers)).step
      (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins (L.repairMarks offers))
    (hTarget : L.ownsType (L.bornEdge i b) A)
    (prio : Offer → ℝ) (fuel : ℕ) {seen : Finset ℕ} {full : List (Action C O)}
    (letCut : let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1
      xs ⊆ full ∧ Chronology P seen xs ∧
        (∀ c o, Action.invoke c o ∈ xs →
          P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) ∧
        (∀ c o, Action.invoke c o ∈ xs →
          outsideCanonical P L (L.asResourceForest.retain (L.repairMarks offers)) c) ∧
        (∀ c o, Action.read c o ∈ xs →
          outsideCanonical P L (L.asResourceForest.retain (L.repairMarks offers)) c))
    (hCatalog : ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p) :
    AssayEvidence P L offers (L.repairMarks offers) full := by
  let S := L.pairPortSpec (L.repairMarks offers) i j b d hStep hTw
  let xs := (timed (prio ∘ P.kind) P.catalog P.next fuel root (prio A)).1
  have hNative := native_pair_root_healthy P L offers hF hP hB hStep hTw
  have hFwd := native_pair_timed_forward P L offers hF hP hB hStep hTw hTarget prio fuel
    letCut.2.1 letCut.2.2.1 letCut.2.2.2.1
  exact AssayEvidence.of_forward P offers S (root:=root) (xs:=xs) letCut.1 letCut.2.1
    (timed_causal _ _ _ _ _ _ ({root},∅) rfl) hF hNative (BirthLog.marks_in_retained_core L offers)
    letCut.2.2.2.2 hFwd.1 hFwd.2.1 hFwd.2.2
    (fun o ho k hK f hCh r =>
      pair_port_choice_excluded i j b d hStep hTw hTarget
        (fun hh => (timed_invocation_below_top (prio ∘ P.kind) P.catalog P.next fuel root
          (prio A) ho).ne (congrArg prio hh)) k hK hCh r)
    (L.rank (L.label j)) (born_pair_rank_level P L j hF) hCatalog

end JSP960.BookJointSurvival.Timeline
