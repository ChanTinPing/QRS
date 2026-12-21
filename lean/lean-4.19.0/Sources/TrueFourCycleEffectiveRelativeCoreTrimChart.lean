module

public import TrueFourCycleEffectiveRelativeCorePhysicalDefect
public import BookJointSurvivalTrimReset
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_core_trimFinset_eq (os : List Offer) (B : Finset Offer) :
    (trimOffers os B).toFinset=os.toFinset.filter (fun a=>a∉B) := by
  ext a
  simp only [List.mem_toFinset,mem_trim_iff,Finset.mem_filter]

def effectiveCoreTrimInclusion (T B : Finset Offer) : CutFace (T.filter (fun a=>a∉B)) ↪ CutFace T :=
  ⟨fun a=>⟨a.val,(Finset.mem_filter.mp a.property).1⟩,fun _ _ h=>Subtype.ext (congrArg (fun q : CutFace T=>q.val) h)⟩

set_option maxHeartbeats 1100000 in
theorem effective_core_trim_chart (g : Graph) (T B : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) :
    let T' := T.filter (fun a=>a∉B)
    let hw' : ∀ q∈T',Eligible g q := fun q hq=>hw q (Finset.mem_filter.mp hq).1
    let C := physicalCatalog g T hw
    let D := effectiveDirectedCoreCatalogue C (fun _=>True) (fun a=>a.val∉B)
    let E := physicalCatalog g T' hw'
    let f := effectiveCoreTrimInclusion T B
    (∀ e,(E.offers e).map f=D.offers e) ∧
    (∀ e a,E.left e a=D.left e (f a)) ∧
    (∀ e a,E.right e a=D.right e (f a)) := by
  intro T' hw' C D E f
  refine ⟨?_,?_,?_⟩
  · intro e
    ext q
    rw [effective_directed_core_catalogue_offer (show (fun _ : CutEdge g=>True) e by trivial)]
    constructor
    · intro hq
      obtain ⟨a,ha,hEq⟩ := Finset.mem_map.mp hq
      subst q
      have hE := (mem_physicalCatalog g T' hw' a e).mp ha
      exact ⟨(mem_physicalCatalog g T hw (f a) e).mpr hE,
        (Finset.mem_filter.mp a.property).2,trivial,trivial⟩
    · rintro ⟨hOld,hKeep,_,_⟩
      let a : CutFace T' := ⟨q.val,Finset.mem_filter.mpr ⟨q.property,hKeep⟩⟩
      exact Finset.mem_map.mpr ⟨a,(mem_physicalCatalog g T' hw' a e).mpr
        ((mem_physicalCatalog g T hw q e).mp hOld),Subtype.ext rfl⟩
  · intros
    rfl
  · intros
    rfl

#print axioms effective_core_trim_chart
end
end JSP960.TrueFourCycle
