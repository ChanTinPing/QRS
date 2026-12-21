module

public import CriticalQueryTrueResidualSimplePathsTwoBoundary
public import CriticalQueryTrueResidualSimplePathsSynchronizedChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

theorem p3_aligned_arm_late_cover
    (hi : ∀ T∈os,Eligible g T) (c : Call Root g os L)
    (p : List (OfferType os)) (t : ℝ) (hP : pathConditions get fuel c t p)
    (hReg : Regular (physicalCall c)) (U : Finset ℕ) (hInside : focusInside c U)
    (born : Address Root g os L→ℕ)
    (hBorn : ∀ o∈ancestryAddresses c p,BornOver o (born o))
    (ts : List (ℕ×ℕ×ℕ))
    (hTs : ts.map Prod.fst=(ancestryAddresses c p).map born)
    (hFace : p.map (faceVerts ∘ Subtype.val)=ts.map (fun w=>{w.1,w.2.1,w.2.2}))
    (big : List (ℕ×ℕ×ℕ)) (hDag : degreeDagTriples U big) (hSub : ts <+ big) (d : ℕ) :
    let C := degreeFocusVertices (follow c (p.take d))
    C.card≤4 ∧ ∀ w∈ts.drop d,
      w.2.1∈C∪((ts.drop d).map Prod.fst).toFinset ∧
      w.2.2∈C∪((ts.drop d).map Prod.fst).toFinset := by
  dsimp only
  obtain ⟨hN,hU⟩:=degree_fresh_labels U _ (degree_dag_fresh U big hDag)
  have hF : degreeFreshAlong U ((ancestryAddresses c p).map born) := by
    rw [←hTs]
    apply degree_fresh_from_nodup U _ (hSub.map _ |>.nodup hN)
    exact fun a ha=>hU a ((hSub.map _).subset ha)
  obtain ⟨hC,hCov⟩:=degree_late_face_roster_for_drop hi c get fuel t p hP
    hReg U hInside born hBorn hF ts hTs hFace d
  exact ⟨hC,fun w hw=>⟨hCov w hw (by simp),hCov w hw (by simp)⟩⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

