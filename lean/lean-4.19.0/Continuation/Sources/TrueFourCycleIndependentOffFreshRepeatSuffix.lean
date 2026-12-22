module

public import TrueFourCycleIndependentOffFreshNativeAnchorArm
public import TrueFourCycleIndependentOffFreshSoleRepeat
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkInjectiveCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical

theorem off_fresh_oriented_end_append (e : ℕ×ℕ) (U V : DegreeGateWord) :
    degreeGateOrientedEnd e (U++V)=degreeGateOrientedEnd (degreeGateOrientedEnd e U) V := by
  induction U generalizing e with
  | nil => rfl
  | cons z U ih => exact ih (degreeGateOrientedNext e (degreeGateOrientedLabel e z))

theorem off_fresh_anchor_end_label (a : ℕ) (V : DegreeGateWord) :
    ∀ x, (∀ b∈degreeGateOrientedWords (a,x) V,b.2=true) →
      ∃ v, degreeGateOrientedEnd (a,x) V=(a,v) ∧
       (x::(degreeGateOrientedWords (a,x) V).map Prod.fst).getLast?=some v := by
  induction V with
  | nil =>
    intro x _
    exact ⟨x,rfl,rfl⟩
  | cons z V ih =>
    intro x hB
    let b := degreeGateOrientedLabel (a,x) z
    have hb : b.2=true := hB _ List.mem_cons_self
    have hN : degreeGateOrientedNext (a,x) b=(a,b.1) := by
      simp [degreeGateOrientedNext,hb]
    have hTail (q) (hq : q∈degreeGateOrientedWords (a,b.1) V) : q.2=true := by
      apply hB q
      change q∈b::degreeGateOrientedWords (degreeGateOrientedNext (a,x) b) V
      exact List.mem_cons_of_mem _ (hN.symm ▸ hq)
    obtain ⟨v,hv,hL⟩ := ih b.1 hTail
    refine ⟨v,?_,?_⟩
    · change degreeGateOrientedEnd (degreeGateOrientedNext (a,x) b) V=(a,v)
      rwa [hN]
    · change (x::b.1::(degreeGateOrientedWords (degreeGateOrientedNext (a,x) b) V).map Prod.fst).getLast?=_
      rwa [List.getLast?_cons_cons,hN]

theorem off_fresh_fixed_anchor_state_injective (a : ℕ) :
    Function.Injective (fun x => degreeGateOrderedState (a,x)) := by
  have hSum (x : ℕ) : min a x+max a x=a+x := by
    rcases le_total a x with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h,Nat.add_comm]
  intro x y h
  have H := congrArg (fun e : Edge=>e.1+e.2) h
  change min a x+max a x=min a y+max a y at H
  rw [hSum,hSum] at H
  omega

def offFreshNativeSuffixWalk (e : ℕ×ℕ) (k : ℕ) (V : DegreeGateWord) (x : ℕ) :
    List ℕ := x::(degreeGateOrientedSuffix e k V).map Prod.fst

/-- Ordered repeat chart with the two retained-anchor entrance states.
Supply their actual selected bits and their already-identified common
physical end, not equality of the two formal cut slots. -/
theorem off_fresh_native_two_suffix_same_end
    (G : Graph) (T : Finset Offer) (hT : ∀ t∈T,Eligible G t)
    (e : ℕ×ℕ) (p : Option Offer) (V W : DegreeGateWord)
    (i j a x y : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hStartV : degreeGateOrientedEnd e (V.take i)=(a,x))
    (hStartW : degreeGateOrientedEnd e (W.take j)=(a,y))
    (hx : x≠a) (hy : y≠a)
    (hxG : canonicalEdge a x∈G) (hyG : canonicalEdge a y∈G)
    (hBitV : ∀ b∈(degreeGateOrientedWords e V).drop i,b.2=true)
    (hBitW : ∀ b∈(degreeGateOrientedWords e W).drop j,b.2=true)
    (hSame : degreeGateWordEnd (degreeGateOrderedState e) V=
      degreeGateWordEnd (degreeGateOrderedState e) W) :
    ∃ v, (offFreshNativeSuffixWalk e i V x).getLast?=some v ∧
      (offFreshNativeSuffixWalk e j W y).getLast?=some v ∧
      (offFreshNativeSuffixWalk e i V x).IsChain (offFreshPhysicalLink G a) ∧
      (offFreshNativeSuffixWalk e j W y).IsChain (offFreshPhysicalLink G a) ∧
      degreeGateWordEnd (degreeGateOrderedState e) V=canonicalEdge a v := by
  have hVS := (degree_gate_oriented_take_allowed T e p V i hV).2
  have hWS := (degree_gate_oriented_take_allowed T e p W j hW).2
  rw [hStartV] at hVS
  rw [hStartW] at hWS
  rw [←degree_gate_oriented_suffix_eq_drop] at hBitV hBitW
  unfold degreeGateOrientedSuffix at hBitV hBitW
  rw [hStartV] at hBitV
  rw [hStartW] at hBitW
  obtain ⟨v,hEndV,hLastV⟩ := off_fresh_anchor_end_label a (V.drop i) x hBitV
  obtain ⟨w,hEndW,hLastW⟩ := off_fresh_anchor_end_label a (W.drop j) y hBitW
  have H₁ : degreeGateOrientedEnd e V=(a,v) := by
    conv_lhs => rw [←List.take_append_drop i V,off_fresh_oriented_end_append,hStartV,hEndV]
  have H₂ : degreeGateOrientedEnd e W=(a,w) := by
    conv_lhs => rw [←List.take_append_drop j W,off_fresh_oriented_end_append,hStartW,hEndW]
  have H := (degree_gate_oriented_end_sound T e p V hV).trans
      (hSame.trans (degree_gate_oriented_end_sound T e p W hW).symm)
  rw [H₁,H₂] at H
  have hEq := off_fresh_fixed_anchor_state_injective a H
  subst w
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · simpa [offFreshNativeSuffixWalk,degreeGateOrientedSuffix,hStartV] using hLastV
  · simpa [offFreshNativeSuffixWalk,degreeGateOrientedSuffix,hStartW] using hLastW
  · simpa [offFreshNativeSuffixWalk,degreeGateOrientedSuffix,hStartV] using
      off_fresh_native_anchor_arm G T hT a (V.drop i) x _ hx hxG hVS hBitV
  · simpa [offFreshNativeSuffixWalk,degreeGateOrientedSuffix,hStartW] using
      off_fresh_native_anchor_arm G T hT a (W.drop j) y _ hy hyG hWS hBitW

  · rw [←degree_gate_oriented_end_sound T e p V hV,H₁]
    rfl

#print axioms off_fresh_native_two_suffix_same_end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
