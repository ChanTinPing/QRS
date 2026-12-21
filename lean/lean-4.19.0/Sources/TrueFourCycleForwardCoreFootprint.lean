module

public import TrueFourCycleForwardAssayPrune
public import BookJointSurvivalPortPropagation
@[expose] public section

/-! A forward fork may have two selected retained children at a root.
There is no unique-successor assumption. Each private read runs down a
basin whose first off-core edge has a unique parent in the exact root
focus. Different paid roots with disjoint foci have disjoint basins. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

def forwardRootFootprint {m : ℕ} (L : BirthLog m) (core focus : Finset Edge) (e : Edge) : Prop :=
  ∃ a p, p∈focus ∧ p∈core ∧ L.resourceParent a=some p ∧
    L.asResourceForest.outsideRoot core a ∧ e∈L.asResourceForest.outsideBasin core a

theorem forward_root_footprint_disjoint {m : ℕ} (L : BirthLog m)
    (core F G : Finset Edge) (hd : Disjoint F G) (e : Edge)
    (hF : forwardRootFootprint L core F e) (hG : forwardRootFootprint L core G e) : False := by
  obtain ⟨a,p,hFp,_,hp,ha,hea⟩ := hF
  obtain ⟨b,q,hGq,_,hq,hb,heb⟩ := hG
  have heq := L.asResourceForest.outside_root_unique_path core ha hb hea.2.2 heb.2.2
  subst b
  have hPQ : p=q := Option.some.inj (hp.symm.trans hq)
  exact Finset.disjoint_left.mp hd hFp (hPQ.symm ▸ hGq)

theorem forward_assay_root_footprint (P : Presentation O C g os)
    {m : ℕ} (L : BirthLog m) (core : Finset Edge)
    (root : C) (hRoot : (P.data root).focus⊆core)
    {xs : List (Action C O)} (hc : Causal P.next ({root},∅) xs)
    (hMoves : ∀ c o,Action.invoke c o∈xs →
      ∃ j : Fin m,faceVerts (P.kind o)=L.birthVertices j ∧
        edge (L.parent j false) (L.parent j true)∈(P.data c).focus ∧
        (P.data (P.next o)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        OutsideCaller P L core (P.next o)) :
    ∀ c o,Action.read c o∈xs →
      ∀ e∈(P.data c).focus,e∉core → forwardRootFootprint L core (P.data root).focus e := by
  let G := fun c => (c=root ∨ OutsideCaller P L core c) ∧
    ∀ e∈(P.data c).focus,e∉core → forwardRootFootprint L core (P.data root).focus e
  have hStart : ReadyGood (O:=O) G ({root},∅) := by
    refine ⟨?_,by simp⟩
    intro c hc
    have he : c=root := hc
    subst c
    exact ⟨Or.inl rfl,fun _ hIn hOut => (hOut (hRoot hIn)).elim⟩
  have hProp := hc.good_callers hStart (fun c o ho hc => by
    obtain ⟨j,_,hp,hf,hOut⟩ := hMoves c o ho
    refine ⟨Or.inr hOut,?_⟩
    let p := edge (L.parent j false) (L.parent j true)
    have hPay (b : Bool) : forwardRootFootprint L core (P.data root).focus (L.bornEdge j b) := by
      let e := L.bornEdge j b
      have he : e∈(P.data (P.next o)).focus := by rw [hf]; cases b <;> simp [e]
      have hP := L.resourceParent_birth j b
      have heOut := (hOut e he).2
      have heN := L.ordinaryWithin (hOut e he).1
      have hpN := L.asResourceForest.closed e heN p hP
      by_cases hpK : p∈core
      · have heRoot : L.asResourceForest.outsideRoot core e := by
          refine ⟨heN,heOut,?_⟩
          intro y hy
          have heq : y=p := Option.some.inj (hy.2.2.2.2.symm.trans hP)
          exact hy.2.2.2.1 (heq.symm ▸ hpK)
        have hcR : c=root := hc.1.resolve_right (fun hx => (hx p hp).2 hpK)
        exact ⟨e,p,hcR ▸ hp,hpK,hP,heRoot,heN,heOut,Relation.ReflTransGen.refl⟩
      · obtain ⟨a,f,hfR,hfK,hfp,ha,hpa⟩ := hc.2 p hp hpK
        exact ⟨a,f,hfR,hfK,hfp,ha,L.asResourceForest.basin_child core
          ⟨heN,hpN,heOut,hpK,hP⟩ hpa⟩
    intro e he _
    rw [hf] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact hPay false
    · exact hPay true)
  exact fun c o ho => (hProp.1 c o ho).2

end
end JSP960.TrueFourCycle
