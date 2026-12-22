module

public import TrueFourCycleIndependentOffNativeSharedUnequalLocalCharges
public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- On an x-carrying arm the strict native encoder already stores
the retained endpoint first. After the entrance there is no fresh
choice bit at every birth, even when the realized labels repeat. -/
theorem off_native_anchor_oriented_step_locked
    (T : Finset Offer) (x s y : ℕ) (τ : Offer) (r : Edge) (p : Option Offer)
    (W : DegreeGateWord) (hW : degreeGateAllowedWord T (edge x s) p ((τ,r)::W))
    (hR : r=edge x y) (hxs : x≠s) (hxy : x≠y) (hsy : s≠y) :
    degreeGateOrientedLabel (x,s) (τ,r)=(y,true) := by
  have he : degreeGateOrderedState (x,s)∈τ.edges := hW.2.2.1
  have hr : r∈degreeGateFirstChildren (degreeGateOrderedState (x,s)) τ :=
    mem_erase.mpr ⟨hW.2.2.2.2.1,List.mem_toFinset.mpr hW.2.2.2.1⟩
  let g := degreeGateThird (degreeGateOrderedState (x,s)) τ
  have hPair : r=edge x g ∨ r=edge s g := by
    change r∈τ.edges.toFinset.erase (degreeGateOrderedState (x,s)) at hr
    rw [degree_gate_ordered_pair_children (x,s) τ he] at hr
    simp only [mem_insert,mem_singleton] at hr
    exact hr
  have hFirst : r=edge x g := by
    rcases hPair with hh|hh
    · exact hh
    · have hEq : edge x y=edge s g := hR.symm.trans hh
      rcases edge_eq_iff.mp hEq with h|h
      · exact (hxs h.1).elim
      · exact (hsy h.2.symm).elim
  have hThird : g=y := by
    rcases edge_eq_iff.mp (hFirst.symm.trans hR) with h|h
    · exact h.2
    · exact (hxy h.1).elim
  unfold degreeGateOrientedLabel
  change (g,decide (r=edge x g))=(y,true)
  simp [hFirst,hThird]

theorem off_native_anchor_oriented_arm_locked
    (T : Finset Offer) (x s : ℕ) (A : List ℕ) (W : DegreeGateWord) (p : Option Offer)
    (hRim : OffShortAliasRimTrace x s A W) (hNo : x∉s::A)
    (hW : degreeGateAllowedWord T (edge x s) p W) :
    degreeGateOrientedWords (x,s) W=A.map (fun y=>(y,true)) := by
  induction A generalizing s W p with
  | nil =>
    cases W with
    | nil => rfl
    | cons q W => simp [OffShortAliasRimTrace] at hRim
  | cons y A ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hRim
    | cons z W =>
      obtain ⟨τ,r⟩ := z
      obtain ⟨_,hR,hsy,hTail⟩ := hRim
      have hxs : x≠s := fun h=>hNo (by simp [h])
      have hxy : x≠y := fun h=>hNo (by simp [h])
      have hNo' : x∉y::A := fun h=>hNo (List.mem_cons_of_mem _ h)
      have hStep := off_native_anchor_oriented_step_locked T x s y τ r p W hW hR hxs hxy hsy
      have hAllowed : degreeGateAllowedWord T (edge x y) (some τ) W := by
        rw [←hR]
        exact hW.2.2.2.2.2
      simp only [degreeGateOrientedWords,hStep,degreeGateOrientedNext,ite_true,List.map_cons]
      rw [ih y W (some τ) hTail hNo' hAllowed]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
