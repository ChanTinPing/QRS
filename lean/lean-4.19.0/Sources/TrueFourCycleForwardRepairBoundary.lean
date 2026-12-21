module

public import TrueFourCycleForwardPositiveOld
public import BookJointSurvivalOutsideForest
public import TrueFourCycleForwardForkGeometry
@[expose] public section

/-! Only finitely many private branch entrances can be swallowed
when a closed selected scaffold is enlarged by the repair ancestors.
Each such entrance is the unique outside root of one repair mark. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival.Timeline
noncomputable section

def forwardRepairBoundary {A : Type*} (T : ResourceForest A) (core marks : Finset A) :
    Finset A := by
  classical
  exact (T.retain marks).filter (fun x => x∉core ∧ ∃ p∈core,T.parent x=some p)

theorem mem_forwardRepairBoundary {A : Type*} (T : ResourceForest A) (core marks : Finset A)
    (x : A) :
    x∈forwardRepairBoundary T core marks ↔ x∈T.retain marks ∧
      x∉core ∧ ∃ p∈core,T.parent x=some p := by
  classical
  exact Finset.mem_filter

theorem forward_trace_back_to_outside_root {A : Type*} (T : ResourceForest A) (core : Finset A)
    (hClosed : ∀ x∈core,∀ p,T.parent x=some p → p∈core)
    {x y : A} (hp : Relation.ReflTransGen T.step x y)
    (hx : x∈T.nodes) (hOut : x∉core) :
    y∈T.nodes ∧ y∉core ∧ Relation.ReflTransGen (T.upOutside core) y x := by
  induction hp with
  | refl => exact ⟨hx,hOut,Relation.ReflTransGen.refl⟩
  | @tail b c hPath hbc ih =>
    obtain ⟨hBN,hBO,hReverse⟩ := ih
    have hCO : c∉core := fun h => hBO (hClosed c h b hbc.2.2)
    exact ⟨hbc.2.1,hCO,hReverse.head ⟨hbc.2.1,hBN,hCO,hBO,hbc.2.2⟩⟩

/-- A path which reenters the base must cross a marked missing parent.
Stopping at that parent is valid even when the built base is not yet
ancestrally closed. -/
theorem forward_route_stops_at_mark_or_remains_outside
    {A : Type*} (T : ResourceForest A) (core marks : Finset A)
    (hGap : ∀ x∈core,∀ p,T.parent x=some p → p∉core → p∈marks)
    {x y : A} (hp : Relation.ReflTransGen T.step x y)
    (hx : x∈T.nodes) (ho : x∉core) :
    (y∈T.nodes ∧ y∉core ∧ Relation.ReflTransGen (T.upOutside core) y x) ∨
      ∃ z∈marks,z∈T.outsideBasin core x := by
  induction hp with
  | refl => exact Or.inl ⟨hx,ho,Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hBN,hBO,hReverse⟩|hDone
    · by_cases hC : c∈core
      · exact Or.inr ⟨b,hGap c hC b hbc.2.2 hBO,hBN,hBO,hReverse⟩
      · exact Or.inl ⟨hbc.2.1,hC,hReverse.head ⟨hbc.2.1,hBN,hC,hBO,hbc.2.2⟩⟩
    · exact Or.inr hDone

theorem forward_repair_boundary_has_owned_mark {A : Type*} (T : ResourceForest A)
    (core marks : Finset A)
    (hGap : ∀ x∈core,∀ p,T.parent x=some p → p∉core → p∈marks)
    {x : A} (hx : x∈forwardRepairBoundary T core marks) :
    ∃ y∈marks,T.outsideRoot core x ∧ y∈T.outsideBasin core x := by
  classical
  obtain ⟨hRet,hOut,p,hIn,hParent⟩ := (mem_forwardRepairBoundary T core marks x).mp hx
  obtain ⟨hX,y,hy,hyStep⟩ := Finset.mem_filter.mp hRet
  have ho : T.outsideRoot core x := by
    refine ⟨hX,hOut,?_⟩
    intro q hq
    have he : q=p := Option.some.inj (hq.2.2.2.2.symm.trans hParent)
    exact hq.2.2.2.1 (he.symm ▸ hIn)
  rcases forward_route_stops_at_mark_or_remains_outside T core marks hGap hyStep hX hOut with
    h|⟨z,hz,h⟩
  · exact ⟨y,hy,ho,h⟩
  · exact ⟨z,hz,ho,h⟩

theorem forward_repair_boundary_card {A : Type*} (T : ResourceForest A)
    (core marks : Finset A)
    (hGap : ∀ x∈core,∀ p,T.parent x=some p → p∉core → p∈marks) :
    (forwardRepairBoundary T core marks).card≤marks.card := by
  classical
  let K := forwardRepairBoundary T core marks
  have owned (x : K) := forward_repair_boundary_has_owned_mark T core marks hGap x.property
  let pick (x : K) : marks := ⟨(owned x).choose,(owned x).choose_spec.1⟩
  have hp (x : K) : T.outsideRoot core x.val ∧ (pick x).val∈T.outsideBasin core x.val :=
    (owned x).choose_spec.2
  have hInj : Function.Injective pick := by
    intro x x' he
    apply Subtype.ext
    have hy : (pick x).val∈T.outsideBasin core x'.val := he.symm ▸ (hp x').2
    exact T.outside_root_unique_path core (hp x).1 (hp x').1 (hp x).2.2.2 hy.2.2
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hInj

theorem forward_repair_tainted_root_count
    {A I : Type*} (T : ResourceForest A) (core marks : Finset A)
    (hGap : ∀ x∈core,∀ p,T.parent x=some p → p∉core → p∈marks)
    (bad : Finset I) (foci : I→Finset A)
    (hDis : ∀ i∈bad,∀ j∈bad,i≠j → Disjoint (foci i) (foci j))
    (hOwn : ∀ i∈bad,∃ x∈forwardRepairBoundary T core marks, ∃ p∈foci i,T.parent x=some p) :
    bad.card≤marks.card := by
  classical
  let K := forwardRepairBoundary T core marks
  have owned (i : bad) := hOwn i.val i.property
  let pick (i : bad) : K := ⟨(owned i).choose,(owned i).choose_spec.1⟩
  have hp (i : bad) : ∃ p∈foci i.val,T.parent (pick i).val=some p :=
    (owned i).choose_spec.2
  have hInj : Function.Injective pick := by
    intro i j he
    by_contra hNe
    have hv : i.val≠j.val := fun h => hNe (Subtype.ext h)
    obtain ⟨p,hpI,hpE⟩ := hp i
    obtain ⟨q,hqI,hqE⟩ := hp j
    rw [he] at hpE
    have hPQ : p=q := Option.some.inj (hpE.symm.trans hqE)
    exact Finset.disjoint_left.mp (hDis i.val i.property j.val j.property hv) hpI (hPQ.symm ▸ hqI)
  have hCard : bad.card≤K.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hInj
  exact hCard.trans (forward_repair_boundary_card T core marks hGap)

theorem forward_root_contacts_card
    {A I : Type*} (marks : Finset A) (bad : Finset I) (foci : I→Finset A)
    (hDis : ∀ i∈bad,∀ j∈bad,i≠j → Disjoint (foci i) (foci j))
    (hOwn : ∀ i∈bad,∃ e∈marks,e∈foci i) :
    bad.card≤marks.card := by
  classical
  let got (i : bad) := hOwn i.val i.property
  let key (i : bad) : marks := ⟨(got i).choose,(got i).choose_spec.1⟩
  have hKey (i : bad) : (key i).val∈foci i.val := (got i).choose_spec.2
  have hInj : Function.Injective key := by
    intro i j he
    by_contra hNe
    have hv : i.val≠j.val := fun h => hNe (Subtype.ext h)
    exact Finset.disjoint_left.mp (hDis i.val i.property j.val j.property hv)
      (hKey i) (he.symm ▸ hKey j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective key hInj

theorem forward_positive_untainted_retained_assay
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (base marks : Finset Edge)
    (hNodes : base⊆L.asResourceForest.nodes)
    (hGap : ∀ e∈base,∀ p,L.resourceParent e=some p → p∉base → p∈marks)
    (hMark : L.repairMarks offers⊆L.asResourceForest.retain marks)
    (root : C) (hRoot : (P.data root).focus⊆base)
    {xs : List (Action C O)} {seen : Finset ℕ}
    (hT : Chronology P seen xs) (hc : Causal P.next ({root},∅) xs)
    (hNative : NativeFocus P L offers root)
    (hAd : ∀ c o,Action.invoke c o∈xs → P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o))
    (hOut : ∀ c o,Action.invoke c o∈xs →
      outsideCanonical P L (base∪L.asResourceForest.retain marks) c)
    (hNoBase : ∀ o,Action.invoke root o∈xs → ∀ j : Fin m,
      faceVerts (P.kind o)=L.birthVertices j →
      edge (L.parent j false) (L.parent j true)∈(P.data root).focus →
      ∀ b,L.bornEdge j b∉base)
    (hNoEntry : ∀ x∈forwardRepairBoundary L.asResourceForest base marks,
      ∀ p∈(P.data root).focus,L.resourceParent x≠some p) :
    let core := base∪L.asResourceForest.retain marks
    ForwardEntering P L.asResourceForest xs ∧
    (∀ c o,Action.read c o∈xs → c=root ∨ OutsideCaller P L core c) ∧
    (∀ c o,Action.invoke c o∈xs →
      ∃ j : Fin m,faceVerts (P.kind o)=L.birthVertices j ∧
        edge (L.parent j false) (L.parent j true)∈(P.data c).focus ∧
        (P.data (P.next o)).focus={L.bornEdge j false,L.bornEdge j true} ∧
        OutsideCaller P L core (P.next o)) := by
  classical
  intro core
  have hClosed : ∀ e∈core,∀ p,L.resourceParent e=some p → p∈core := by
    intro e he p hp
    rcases Finset.mem_union.mp he with hb|hr
    · by_cases hP : p∈base
      · exact Finset.mem_union_left _ hP
      · apply Finset.mem_union_right
        have hNp := L.asResourceForest.closed e (hNodes hb) p hp
        exact Finset.mem_filter.mpr ⟨hNp,p,hGap e hb p hp hP,Relation.ReflTransGen.refl⟩
    · exact Finset.mem_union_right _ (L.asResourceForest.retain_closed _ _ hr _ hp)
  apply retained_assay_forward P L offers core (hMark.trans Finset.subset_union_right)
    hClosed hT hc hNative hAd hOut
  intro o ho j hj hp b hMem
  rcases Finset.mem_union.mp hMem with hb|hr
  · exact hNoBase o ho j hj hp b hb
  · have hn := hNoBase o ho j hj hp b
    have hR := L.resourceParent_birth j b
    have he : L.bornEdge j b∈forwardRepairBoundary L.asResourceForest base marks :=
      (mem_forwardRepairBoundary L.asResourceForest base marks _).mpr ⟨hr,hn,_,hRoot hp,hR⟩
    exact (hNoEntry _ he _ hp) hR

end
end JSP960.TrueFourCycle
