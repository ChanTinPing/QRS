module

public import BookJointSurvivalPortInstances
@[expose] public section

/-! Retained roots and their actual completed earlier scans occupy only
their own outside ports. The port exclusion follows from the actual
target priority, not from fixing the outside trace as data. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

def PortSupported {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S : PortSpec L marks) (c : C) : Prop :=
  ∀ e ∈ (P.data c).focus, e ∉ L.asResourceForest.retain marks →
    e ∈ L.asResourceForest.callFootprint (L.asResourceForest.retain marks) S.ports

theorem PortSpec.root_port_supported {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (S : PortSpec L marks) (root : C) (hf : (P.data root).focus = S.focus) :
    PortSupported P S root := by
  intro e he hOff
  have hF : e ∈ S.focus := hf ▸ he
  have hE := S.focusWithin hF
  have hp : e ∈ S.ports := (S.mem_ports_iff e).mpr ⟨hE,hOff,Or.inl hF⟩
  exact ⟨e,hp,hE,hOff,Relation.ReflTransGen.refl⟩

/-- Combine forward movement with the uniquely blocked initial birth
to track every actual reader's physical caller to its own port. -/
theorem retained_assay_ports {m : ℕ} {L : BirthLog m} {marks : Finset Edge} (S : PortSpec L marks)
    (root : C) (hf : (P.data root).focus = S.focus)
    {xs : List (Action C O)} (hc : Causal P.next ({root},∅) xs)
    (hMoves : ∀ c o, Action.invoke c o ∈ xs →
      ∃ k : Fin m, faceVerts (P.kind o) = L.birthVertices k ∧
        edge (L.parent k false) (L.parent k true) ∈ (P.data c).focus ∧
        (P.data (P.next o)).focus = {L.bornEdge k false,L.bornEdge k true} ∧
        OutsideCaller P L (L.asResourceForest.retain marks) (P.next o))
    (hKillChoice : ∀ o, Action.invoke root o ∈ xs → ∀ k : Fin m,
      faceVerts (P.kind o) = L.birthVertices k →
      ∀ f, S.chosen (edge (L.parent k false) (L.parent k true)) = some f →
        ∀ b, ¬ L.sameBirth (L.bornEdge k b) f) :
    ∀ c o, Action.read c o ∈ xs → PortSupported P S c := by
  let core := L.asResourceForest.retain marks
  let G : C → Prop := fun c => PortSupported P S c ∧ (c = root ∨ OutsideCaller P L core c)
  have hRoot := PortSpec.root_port_supported P S root hf
  have H := hc.good_callers (G:=G)
    (⟨fun c hc => by
       have he : c = root := hc
       subst c
       exact ⟨hRoot,Or.inl rfl⟩, by simp⟩ : ReadyGood G ({root},∅)) ?_
  · intro c o ho
    exact (H.1 c o ho).1
  · intro c o ho hC
    obtain ⟨k,hK,hP,he,hOut⟩ := hMoves c o ho
    refine ⟨?_,Or.inr hOut⟩
    have prove_born (b : Bool) : L.bornEdge k b ∈ L.asResourceForest.callFootprint core S.ports := by
      let p := edge (L.parent k false) (L.parent k true)
      let e := L.bornEdge k b
      have heF : e ∈ (P.data (P.next o)).focus := by rw [he]; cases b <;> simp [e]
      have heO := (hOut e heF).2
      have heN := L.ordinaryWithin (L.bornEdge_ordinary k b)
      have hpN := L.asResourceForest.closed e heN p (L.resourceParent_birth k b)
      by_cases hpR : p ∈ core
      · have hCR : c = root := hC.2.resolve_right (fun hh => (hh p hP).2 hpR)
        subst c
        have hpF : p ∈ S.focus := hf ▸ hP
        have hPort := (S.mem_ports_iff e).mpr ⟨heN,heO,Or.inr
          ⟨p,hpF,hpR,L.resourceParent_birth k b,fun f hF => hKillChoice o ho k hK f hF b⟩⟩
        exact ⟨e,hPort,heN,heO,Relation.ReflTransGen.refl⟩
      · obtain ⟨a,hA,ha⟩ := hC.1 p hP hpR
        exact ⟨a,hA,L.asResourceForest.basin_child core
          ⟨heN,hpN,heO,hpR,L.resourceParent_birth k b⟩ ha⟩
    intro e he' _
    rw [he] at he'
    simp only [Finset.mem_insert,Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact prove_born false
    · exact prove_born true

/-- Any other type invoked below the selected physical cutoff cannot
be the chosen birth, not even through its unretained sibling. -/
theorem pair_port_choice_excluded {m : ℕ} {L : BirthLog m} {marks : Finset Edge}
    (i j : Fin m) (b d : Bool)
    (hStep : (L.asResourceForest.chainForest marks).step (L.bornEdge j d) (L.bornEdge i b))
    (hTw : j ∉ L.retainedTwins marks) {A B : Offer}
    (hA : L.ownsType (L.bornEdge i b) A) (hne : B ≠ A)
    (k : Fin m) (hB : faceVerts B = L.birthVertices k)
    {p f : Edge} (hF : (L.pairPortSpec marks i j b d hStep hTw).chosen p = some f)
    (r : Bool) : ¬ L.sameBirth (L.bornEdge k r) f := by
  intro h
  have hf : L.bornEdge i b = f := Option.some.inj hF
  subst f
  obtain ⟨s,x,y,hX,hY⟩ := h
  have hx : (k,r) = (s,x) := L.birth_code_injective hX
  have hy : (i,b) = (s,y) := L.birth_code_injective hY
  have hEq : k = i := (congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm
  have hOwn : L.ownsType (L.bornEdge i b) B := ⟨i,b,rfl,hB.trans (congrArg L.birthVertices hEq)⟩
  exact hne (L.ownsType_unique hOwn hA)

end JSP960.BookJointSurvival.Timeline
