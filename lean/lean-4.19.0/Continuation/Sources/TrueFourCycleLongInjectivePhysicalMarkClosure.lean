module

public import TrueFourCycleLongInjectivePhysicalTwoArms
public import BookSingleSurvivalAllPairPool
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

def longInjectiveParentOld (u x : ℕ) (old : Finset ℕ) (p : Option Offer) : Prop :=
  ∀ t,some t=p→∃ w,w∈old ∧ faceVerts t={u,x,w}

theorem longInjective_penultimate_suffix (x : ℕ) (xs : List ℕ) (w : ℕ)
    (hw : longInjectiveArmPenultimate x xs=some w) :
    ∃ P : List ℕ, x::xs=P++[w,longInjectiveArmEnd x xs] := by
  induction xs generalizing x with
  | nil => simp [longInjectiveArmPenultimate] at hw
  | cons y ys ih =>
    cases ys with
    | nil =>
      have h : x=w := by simpa [longInjectiveArmPenultimate] using hw
      exact ⟨[],by simp [h,longInjectiveArmEnd]⟩
    | cons z zs =>
      obtain ⟨P,hP⟩ := ih y hw
      exact ⟨x::P,congrArg (List.cons x) hP⟩

theorem longInjective_penultimate_mem (x : ℕ) (xs : List ℕ) (w : ℕ)
    (hw : longInjectiveArmPenultimate x xs=some w) : w∈x::xs := by
  obtain ⟨P,hP⟩ := longInjective_penultimate_suffix x xs w hw
  rw [hP]
  simp

theorem longInjective_penultimate_mem_tail (x : ℕ) (xs : List ℕ) (w : ℕ)
    (hh : 2≤xs.length) (hw : longInjectiveArmPenultimate x xs=some w) : w∈xs := by
  cases xs with
  | nil => simp at hh
  | cons y ys =>
    cases ys with
    | nil => simp at hh
    | cons z zs => exact longInjective_penultimate_mem y (z::zs) w hw

theorem longInjective_arm_end_mem_tail (x : ℕ) (xs : List ℕ) (h : xs≠[]) :
    longInjectiveArmEnd x xs∈xs := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons y ys => exact longInjective_arm_end_mem y ys

theorem longInjective_penultimate_ne_end (x : ℕ) (xs : List ℕ) (w : ℕ)
    (hN : (x::xs).Nodup) (hw : longInjectiveArmPenultimate x xs=some w) :
    w≠longInjectiveArmEnd x xs := by
  obtain ⟨P,hP⟩ := longInjective_penultimate_suffix x xs w hw
  rw [hP] at hN
  have H := (List.nodup_append.mp hN).2.1
  simpa using H

/-- Every terminal seam is admitted, including an empty arm.
If the other arm is empty, the penultimate of this arm is new
because the long predicate gives at least two total arm steps. -/
theorem longInjective_left_seam_admitted
    (u x y : ℕ) (as bs : List ℕ) (old : Finset ℕ) (τ : Offer)
    (p : Option Offer) (W : DegreeGateWord)
    (hx : x∈old) (hy : y∈old) (hU : ∀ z∈x::as,z≠u)
    (hOld : longInjectiveProtectedArms old as bs)
    (hLength : 2≤as.length+bs.length)
    (hP : longInjectiveParentOld u x old p)
    (hRead : longInjectiveArmRead u x as W)
    (hτ : faceVerts τ={u,longInjectiveArmEnd x as,longInjectiveArmEnd y bs})
    (hBx : longInjectiveArmEnd y bs≠u)
    (hEnds : longInjectiveArmEnd x as≠longInjectiveArmEnd y bs) :
    some τ≠degreeGateWordLast p W := by
  have hn : (x::as).Nodup := List.nodup_cons.mpr
    ⟨fun hz=>hOld.2.2.1 x hz hx,hOld.1⟩
  refine longInjective_arm_seam_not_parent u x as W p _ τ hRead hτ ?_ ?_
  · intro w hw
    have hm := longInjective_penultimate_mem x as w hw
    refine ⟨hU w hm,longInjective_penultimate_ne_end x as w hn hw,?_⟩
    intro hEq
    by_cases hh : bs=[]
    · have hAs : 2≤as.length := by simpa [hh] using hLength
      have hwm := longInjective_penultimate_mem_tail x as w hAs hw
      have hwy : w=y := by simpa [hh,longInjectiveArmEnd] using hEq
      exact hOld.2.2.1 w hwm (hwy.symm ▸ hy)
    · have hBm := longInjective_arm_end_mem_tail y bs hh
      have hmw : w∈bs := hEq.symm ▸ hBm
      rcases List.mem_cons.mp hm with hX|hA
      · exact hOld.2.2.2.1 w hmw (hX.symm ▸ hx)
      · exact List.disjoint_left.mp hOld.2.2.2.2 hA hmw
  · intro hNil hp
    have hh : bs≠[] := by intro h; simp [h,hNil] at hLength
    have hb := longInjective_arm_end_mem_tail y bs hh
    obtain ⟨w,hw,hFace⟩ := hP τ hp
    have hz : longInjectiveArmEnd y bs∈faceVerts τ := by rw [hτ];simp
    rw [hFace] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with h|h|h
    · exact hBx h
    · exact hEnds (by simpa [hNil,longInjectiveArmEnd] using h.symm)
    · exact hOld.2.2.2.1 _ hb (h.symm ▸ hw)

/-- Both original marks belong to the finite actual direct rosters.
This theorem fixes ordered root spokes; applying it after the genuine
common positive prefix does not identify the two child resources. -/
theorem longInjective_actual_two_closing_marks
    (n : ℕ) (G : Graph) (u x y : ℕ) (as bs : List ℕ)
    (old : Finset ℕ) (p r : Option Offer) (d : ℕ)
    (τ : Offer) (A B : DegreeGateWord)
    (hx : x∈old) (hy : y∈old)
    (hU : ∀ z∈x::as,z≠u) (hV : ∀ z∈y::bs,z≠u)
    (hOld : longInjectiveProtectedArms old as bs)
    (hLength : 2≤as.length+bs.length)
    (hPA : longInjectiveParentOld u x old p) (hPB : longInjectiveParentOld u y old r)
    (hRA : longInjectiveArmRead u x as A) (hRB : longInjectiveArmRead u y bs B)
    (hdA : as.length<d) (hdB : bs.length<d)
    (hEnds : longInjectiveArmEnd x as≠longInjectiveArmEnd y bs)
    (hT : τ∈liveProposals (physicalCompleteOffers n) G)
    (hτ : faceVerts τ={u,longInjectiveArmEnd x as,longInjectiveArmEnd y bs})
    (hA : degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u x) p A)
    (hB : degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u y) r B) :
    let T := liveProposals (physicalCompleteOffers n) G
    (A,τ)∈degreeGateDirectRoster T d (edge u x) p ∧
      (B,τ)∈degreeGateDirectRoster T d (edge u y) r := by
  intro T
  have hxE := hU _ (longInjective_arm_end_mem x as)
  have hyE := hV _ (longInjective_arm_end_mem y bs)
  have hτ' : faceVerts τ={u,longInjectiveArmEnd y bs,longInjectiveArmEnd x as} := by
    rw [hτ]
    ext z
    simp [or_comm,or_left_comm,or_assoc]
  have hSwap : longInjectiveProtectedArms old bs as :=
    ⟨hOld.2.1,hOld.1,hOld.2.2.2.1,hOld.2.2.1,hOld.2.2.2.2.symm⟩
  have hE := JSP960.BookSingleSurvival.AllPairPool.face_edges_three τ u
    (longInjectiveArmEnd x as) (longInjectiveArmEnd y bs) hxE.symm hyE hEnds.symm hτ
  have hL : edge u (longInjectiveArmEnd x as)∈τ.edges := by
    have : edge u (longInjectiveArmEnd x as)∈faceEdges τ := by rw [hE];simp
    simpa only [faceEdges,List.mem_toFinset] using this
  have hR : edge u (longInjectiveArmEnd y bs)∈τ.edges := by
    have : edge u (longInjectiveArmEnd y bs)∈faceEdges τ := by rw [hE];simp
    simpa only [faceEdges,List.mem_toFinset] using this
  refine ⟨longInjective_arm_marked_mem n G u x as A p τ d hdA hRA hA hT
    (longInjective_left_seam_admitted u x y as bs old τ p A hx hy hU hOld hLength hPA hRA hτ hyE hEnds) hL,
    longInjective_arm_marked_mem n G u y bs B r τ d hdB hRB hB hT
    (longInjective_left_seam_admitted u y x bs as old τ r B hy hx hV hSwap
      (by omega) hPB hRB hτ' hxE hEnds.symm) hR⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
