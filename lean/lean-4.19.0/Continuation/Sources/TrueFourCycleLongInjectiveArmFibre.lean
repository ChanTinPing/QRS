module

public import TrueFourCycleLongInjectivePhysicalMarkClosure
public import TrueFourCycleLongInjectiveForkAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- One physical word cannot decode to two different ordered vertex
paths on the same anchor. The actual second resource is the inverse
code for each birth label. -/
theorem longInjective_arm_vertices_injective (u x : ℕ) (W : DegreeGateWord)
    (as bs : List ℕ) (hA : longInjectiveArmRead u x as W)
    (hB : longInjectiveArmRead u x bs W) : as=bs := by
  induction W generalizing x as bs with
  | nil => cases as <;> cases bs <;> simp_all [longInjectiveArmRead]
  | cons z W ih =>
    obtain ⟨t,e⟩ := z
    cases as with
    | nil => exact False.elim hA
    | cons a as =>
      cases bs with
      | nil => exact False.elim hB
      | cons b bs =>
        have hE : edge u a=edge u b := hA.2.1.symm.trans hB.2.1
        have hEq : a=b := by
          rcases edge_eq_iff.mp hE with h|h
          · exact h.2
          · exact h.2.trans h.1
        subst b
        exact congrArg (List.cons a) (ih a as bs hA.2.2 hB.2.2)

abbrev LongInjectiveRawLocal := Offer×DegreeGateWord×DegreeGateWord

def longInjectiveOrderedPhysicalRead
    (n : ℕ) (G : Graph) (u x y : ℕ) (p r : Option Offer)
    (P : List ℕ×List ℕ) (Q : LongInjectiveRawLocal) : Prop :=
  Q.1∈liveProposals (physicalCompleteOffers n) G ∧
  faceVerts Q.1={u,longInjectiveArmEnd x P.1,longInjectiveArmEnd y P.2} ∧
  longInjectiveArmRead u x P.1 Q.2.1 ∧ longInjectiveArmRead u y P.2 Q.2.2 ∧
  degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u x) p Q.2.1 ∧
  degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u y) r Q.2.2

/-- Exact weight-preserving bijection on the decoded physical local
carrier. The caller must still show its compatible-sigma fibre is
exactly this decoded carrier; the theorem does not assume that alias. -/
def longInjective_ordered_physical_fibre_equiv
    (n : ℕ) (G : Graph) (u x y : ℕ) (p r : Option Offer) (Allowed : List ℕ×List ℕ→Prop)
    (hTotal : ∀ P,Allowed P→∃! Q,longInjectiveOrderedPhysicalRead n G u x y p r P Q) :
    {P // Allowed P} ≃
      {Q : LongInjectiveRawLocal // ∃ P,Allowed P ∧
        longInjectiveOrderedPhysicalRead n G u x y p r P Q} := by
  let f (P : {P // Allowed P}) :=
    Classical.choose ((hTotal P.val P.property).exists)
  have hf (P : {P // Allowed P}) :=
    Classical.choose_spec ((hTotal P.val P.property).exists)
  let g (Q : {Q : LongInjectiveRawLocal // ∃ P,Allowed P ∧
      longInjectiveOrderedPhysicalRead n G u x y p r P Q}) := Classical.choose Q.property
  have hg (Q : {Q : LongInjectiveRawLocal // ∃ P,Allowed P ∧
      longInjectiveOrderedPhysicalRead n G u x y p r P Q}) :=
    Classical.choose_spec Q.property
  refine
    { toFun := fun P=>⟨f P,⟨P.val,P.property,hf P⟩⟩
      invFun := fun Q=>⟨g Q,(hg Q).1⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro P
    let Q : {Q : LongInjectiveRawLocal // ∃ U,Allowed U ∧
        longInjectiveOrderedPhysicalRead n G u x y p r U Q} :=
      ⟨f P,⟨P.val,P.property,hf P⟩⟩
    change (⟨g Q,(hg Q).1⟩ : {P // Allowed P})=P
    apply Subtype.ext
    exact Prod.ext
      (longInjective_arm_vertices_injective u x Q.val.2.1 _ _ (hg Q).2.2.2.1 (hf P).2.2.1)
      (longInjective_arm_vertices_injective u y Q.val.2.2 _ _ (hg Q).2.2.2.2.1 (hf P).2.2.2.1)
  · intro Q
    apply Subtype.ext
    let P : {P // Allowed P} := ⟨g Q,(hg Q).1⟩
    change f P=Q.val
    obtain ⟨q,hq,hUn⟩ := hTotal P.val P.property
    exact (hUn (f P) (hf P)).trans (hUn Q.val (hg Q).2).symm

/-- Assemble the list of vertices after the designated start. Reversal
of the second arm is exact and does not double count the seam. -/
def longInjectiveSeamVertices (y : ℕ) (P : List ℕ×List ℕ) : List ℕ :=
  P.1++P.2.reverse++[y]

theorem longInjective_seam_vertices_injective_at (y a : ℕ)
    (P Q : List ℕ×List ℕ) (hP : P.1.length=a) (hQ : Q.1.length=a)
    (h : longInjectiveSeamVertices y P=longInjectiveSeamVertices y Q) : P=Q := by
  have hL := congrArg (List.take a) h
  have hR := congrArg (List.drop a) h
  unfold longInjectiveSeamVertices at hL hR
  rw [List.append_assoc,List.append_assoc,←hP,List.take_left,hP,←hQ,List.take_left] at hL
  rw [List.append_assoc,List.append_assoc,←hP,List.drop_left,hP,←hQ,List.drop_left] at hR
  have hRev := List.append_cancel_right hR
  exact Prod.ext hL (List.reverse_injective hRev)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
