module

public import TrueFourCycleLongInjectivePhysicalArm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

def longInjectiveArmEnd : ℕ→List ℕ→ℕ
  | x,[] => x
  | _,y::ys => longInjectiveArmEnd y ys

def longInjectiveArmPenultimate : ℕ→List ℕ→Option ℕ
  | _,[] => none
  | x,[_] => some x
  | _,y::z::ys => longInjectiveArmPenultimate y (z::ys)

theorem longInjective_arm_cursor (u x : ℕ) (xs : List ℕ) (W : DegreeGateWord)
    (h : longInjectiveArmRead u x xs W) :
    degreeGateWordEnd (edge u x) W=edge u (longInjectiveArmEnd x xs) := by
  induction xs generalizing x W with
  | nil =>
    have hW := longInjective_arm_read_length u x [] W h
    cases W <;> simp_all [degreeGateWordEnd,longInjectiveArmEnd]
  | cons y ys ih =>
    cases W with
    | nil => exact False.elim h
    | cons z W =>
      obtain ⟨t,e⟩ := z
      change degreeGateWordEnd (edge u x) ([(t,e)]++W)=_
      rw [degree_gate_word_end_append,show degreeGateWordEnd (edge u x) [(t,e)]=e from rfl,
        h.2.1]
      exact ih y W h.2.2

theorem longInjective_arm_actual_last (u x : ℕ) (xs : List ℕ) (W : DegreeGateWord)
    (p : Option Offer) (w : ℕ) (hw : longInjectiveArmPenultimate x xs=some w)
    (h : longInjectiveArmRead u x xs W) :
    ∃ t, degreeGateWordLast p W=some t ∧
      faceVerts t={u,w,longInjectiveArmEnd x xs} := by
  induction xs generalizing x W p with
  | nil => simp [longInjectiveArmPenultimate] at hw
  | cons y ys ih =>
    cases W with
    | nil => exact False.elim h
    | cons z W =>
      obtain ⟨t,e⟩ := z
      cases ys with
      | nil =>
        have hOld : x=w := by simpa [longInjectiveArmPenultimate] using hw
        have hLen := longInjective_arm_read_length u y [] W h.2.2
        have hNil : W=[] := List.length_eq_zero_iff.mp hLen
        subst W
        exact ⟨t,rfl,by simpa [hOld,longInjectiveArmEnd] using h.1⟩
      | cons y' ys =>
        have H := ih y W (some t) hw h.2.2
        obtain ⟨t',ht',hV⟩ := H
        refine ⟨t',?_,hV⟩
        change degreeGateWordLast p ([(t,e)]++W)=_
        rw [degree_gate_word_last_append]
        exact ht'

theorem longInjective_arm_end_mem (x : ℕ) (xs : List ℕ) :
    longInjectiveArmEnd x xs∈x::xs := by
  induction xs generalizing x with
  | nil => simp [longInjectiveArmEnd]
  | cons y ys ih => exact List.mem_cons_of_mem x (ih y)

/-- Finite closing mark with the actual terminal proposal. It is
enough to compare the old third label with the other anchor endpoint.
The parent-invariant input is used only for an empty arm. -/
theorem longInjective_arm_seam_not_parent (u x : ℕ) (xs : List ℕ) (W : DegreeGateWord)
    (p : Option Offer) (v : ℕ) (τ : Offer) (hRead : longInjectiveArmRead u x xs W)
    (hτ : faceVerts τ={u,longInjectiveArmEnd x xs,v})
    (hExtra : ∀ w,longInjectiveArmPenultimate x xs=some w →
      w≠u ∧ w≠longInjectiveArmEnd x xs ∧ w≠v)
    (hEmpty : xs=[] → some τ≠p) :
    some τ≠degreeGateWordLast p W := by
  cases xs with
  | nil =>
    have hLen := longInjective_arm_read_length u x [] W hRead
    have hW : W=[] := List.length_eq_zero_iff.mp hLen
    subst W
    exact hEmpty rfl
  | cons y ys =>
    have hSome : ∃ w,longInjectiveArmPenultimate x (y::ys)=some w := by
      clear hRead hτ hExtra hEmpty
      induction ys generalizing x y with
      | nil => exact ⟨x,rfl⟩
      | cons z zs ih => exact ih y z
    obtain ⟨w,hw⟩ := hSome
    obtain ⟨s,hs,hFace⟩ := longInjective_arm_actual_last u x (y::ys) W p w hw hRead
    intro hEq
    have hTS : τ=s := Option.some.inj (hEq.trans hs)
    have hm : w∈faceVerts τ := by
      rw [hTS,hFace]
      simp
    rw [hτ] at hm
    simp only [mem_insert,mem_singleton] at hm
    obtain ⟨h1,h2,h3⟩ := hExtra w hw
    exact hm.elim h1 (fun h=>h.elim h2 h3)

theorem longInjective_arm_marked_mem (n : ℕ) (G : Graph) (u x : ℕ)
    (xs : List ℕ) (W : DegreeGateWord) (p : Option Offer) (τ : Offer) (d : ℕ)
    (hd : xs.length<d)
    (hRead : longInjectiveArmRead u x xs W)
    (hWord : degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u x) p W)
    (hτ : τ∈liveProposals (physicalCompleteOffers n) G)
    (hne : some τ≠degreeGateWordLast p W)
    (hInc : edge u (longInjectiveArmEnd x xs)∈τ.edges) :
    (W,τ)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers n) G) d (edge u x) p := by
  apply (degree_gate_direct_roster_spec _ _ _ _ _ _).mpr
  refine ⟨hWord,?_,hτ,hne,?_⟩
  · rwa [longInjective_arm_read_length u x xs W hRead]
  · rwa [longInjective_arm_cursor u x xs W hRead]

/-- Both named arms are physically replayed, the common closing
type is the unique actual eligible seam, and the label-pair readout
cannot have two different raw words in either orientation. -/
theorem longInjective_physical_two_arm_ordered
    (n : ℕ) (G : Graph) (u : ℕ) (hu : u<n)
    (x y : ℕ) (as bs : List ℕ) (p r : Option Offer) (old : Finset ℕ)
    (hx : x∈old) (hy : y∈old)
    (hA : ∀ z∈x::as,z<n ∧ z≠u ∧ edge u z∈G)
    (hB : ∀ z∈y::bs,z<n ∧ z≠u ∧ edge u z∈G)
    (hWalkA : longInjectiveLinkWalk G x as) (hWalkB : longInjectiveLinkWalk G y bs)
    (hPA : longInjectiveArmParent u x as p) (hPB : longInjectiveArmParent u y bs r)
    (hOld : longInjectiveProtectedArms old as bs)
    (hEnd : longInjectiveArmEnd x as≠longInjectiveArmEnd y bs)
    (hEdge : edge (longInjectiveArmEnd x as) (longInjectiveArmEnd y bs)∈G) :
    ∃! Q : Offer×DegreeGateWord×DegreeGateWord,
      Q.1∈liveProposals (physicalCompleteOffers n) G ∧
      faceVerts Q.1={u,longInjectiveArmEnd x as,longInjectiveArmEnd y bs} ∧
      longInjectiveArmRead u x as Q.2.1 ∧ longInjectiveArmRead u y bs Q.2.2 ∧
      degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u x) p Q.2.1 ∧
      degreeGateAllowedWord (liveProposals (physicalCompleteOffers n) G) (edge u y) r Q.2.2 := by
  have hNA : (x::as).Nodup := List.nodup_cons.mpr
    ⟨fun hz=>hOld.2.2.1 x hz hx,hOld.1⟩
  have hNB : (y::bs).Nodup := List.nodup_cons.mpr
    ⟨fun hz=>hOld.2.2.2.1 y hz hy,hOld.2.1⟩
  obtain ⟨A,⟨hRA,hWA⟩,_⟩ :=
    longInjective_physical_arm_exists_unique n G u hu x as p hA hNA hWalkA hPA
  obtain ⟨B,⟨hRB,hWB⟩,_⟩ :=
    longInjective_physical_arm_exists_unique n G u hu y bs r hB hNB hWalkB hPB
  have hXA := hA _ (longInjective_arm_end_mem x as)
  have hYB := hB _ (longInjective_arm_end_mem y bs)
  obtain ⟨τ,⟨hT,hV⟩,hUnique⟩ :=
    (longInjective_physical_seam_iff n G u _ _ hu hXA.1 hYB.1 hXA.2.1.symm hYB.2.1.symm
      hEnd hXA.2.2 hYB.2.2).mp hEdge
  refine ⟨(τ,A,B),⟨hT,hV,hRA,hRB,hWA,hWB⟩,?_⟩
  rintro ⟨t,A',B'⟩ ⟨ht,hV',hA',hB',_,_⟩
  exact Prod.ext (hUnique t ⟨ht,hV'⟩)
    (Prod.ext (longInjective_arm_read_injective u x as A' A hA' hRA)
      (longInjective_arm_read_injective u y bs B' B hB' hRB))

#print axioms longInjective_arm_seam_not_parent
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
