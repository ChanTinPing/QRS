module

public import TrueFourCycleIndependentOffFreshSeamlessDecode
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPathTrace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Read the literal native ordered word, not a new link-walk sample.
Once the retained anchor is in the first focus slot, keeping that
anchor says precisely that every native child bit is true. -/
theorem off_fresh_native_anchor_arm
    (G : Graph) (T : Finset Offer) (hT : ∀ t∈T,Eligible G t)
    (a : ℕ) (W : DegreeGateWord) :
    ∀ x p, x≠a → canonicalEdge a x∈G →
      degreeGateAllowedWord T (degreeGateOrderedState (a,x)) p W →
      (∀ b∈degreeGateOrientedWords (a,x) W,b.2=true) →
      (x::(degreeGateOrientedWords (a,x) W).map Prod.fst).IsChain
        (offFreshPhysicalLink G a) := by
  induction W with
  | nil => intro x p hx hax hW hB; simp [degreeGateOrientedWords]
  | cons z W ih =>
      intro x p hx hax hW hB
      let b := degreeGateOrientedLabel (a,x) z
      have hHead : b∈degreeGateOrientedWords (a,x) (z::W) := List.mem_cons_self
      have hBit : b.2=true := hB b hHead
      have hNext : degreeGateOrientedNext (a,x) b=(a,b.1) := by
        simp [degreeGateOrientedNext,hBit]
      have hSpoke := degree_gate_oriented_trace_spokes_live G T hT (a,x) p (z::W)
        hW ((a,x),b.1) (by exact List.mem_cons_self)
      obtain ⟨_,_,hz,hz₀,hz₁,hStop⟩ := hW
      have hZ := degree_gate_third_desc (degreeGateOrderedState (a,x)) z.1 hz
      have hBoth : b.1≠a ∧ b.1≠x := by
        have hpair : b.1 ≠ min a x ∧ b.1 ≠ max a x := ⟨hZ.1,hZ.2.1⟩
        rcases le_total a x with h|h
        · rwa [min_eq_left h,max_eq_right h] at hpair
        · rw [min_eq_right h,max_eq_left h] at hpair
          exact hpair.symm
      obtain ⟨hNewA,hNewX⟩ := hBoth
      have hChild : z.2∈degreeGateFirstChildren (degreeGateOrderedState (a,x)) z.1 :=
        mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩
      have hC := degree_gate_oriented_child_sound (a,x) z hz hChild
      change degreeGateOrderedState (degreeGateOrientedNext (a,x) b)=z.2 at hC
      rw [hNext] at hC
      have hWord : degreeGateAllowedWord T (degreeGateOrderedState (a,b.1)) (some z.1) W :=
        hC.symm ▸ hStop
      have hMore : ∀ q∈degreeGateOrientedWords (a,b.1) W,q.2=true := by
        intro q hq
        apply hB
        change q∈b::degreeGateOrientedWords (degreeGateOrientedNext (a,x) b) W
        rw [hNext]
        exact List.mem_cons_of_mem _ hq
      have hLink : offFreshPhysicalLink G a x b.1 := by
        refine ⟨hNewX.symm,hx,hNewA,?_,?_,?_⟩
        all_goals simp only [JSP960.BookJointSurvival.edge,canonicalEdge,List.mem_toFinset] at *
        · exact hax
        · exact hSpoke.1
        · exact hSpoke.2
      change (x::b.1::(degreeGateOrientedWords (degreeGateOrientedNext (a,x) b) W).map Prod.fst).IsChain
        (offFreshPhysicalLink G a)
      rw [hNext]
      exact List.isChain_cons_cons.mpr ⟨hLink,ih b.1 (some z.1) hNewA hSpoke.1 hWord hMore⟩

/-- The entrance focus may have the anchor second. Then retaining it
has false first bit, followed by true bits in the native suffix. This
keeps the entrance orientation rather than silently sorting it. -/
theorem off_fresh_native_anchor_arm_flipped
    (G : Graph) (T : Finset Offer) (hT : ∀ t∈T,Eligible G t)
    (a x : ℕ) (p : Option Offer) (z : Offer×Edge) (W : DegreeGateWord)
    (hx : x≠a) (hax : canonicalEdge a x∈G)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState (x,a)) p (z::W))
    (hBit : (degreeGateOrientedLabel (x,a) z).2=false)
    (hBits : ∀ q∈(degreeGateOrientedWords (x,a) (z::W)).tail,q.2=true) :
    (x::(degreeGateOrientedWords (x,a) (z::W)).map Prod.fst).IsChain
      (offFreshPhysicalLink G a) := by
  let b := degreeGateOrientedLabel (x,a) z
  have hNext : degreeGateOrientedNext (x,a) b=(a,b.1) := by
    simp [degreeGateOrientedNext,b,hBit]
  have hSpoke := degree_gate_oriented_trace_spokes_live G T hT (x,a) p (z::W)
    hW ((x,a),b.1) (by exact List.mem_cons_self)
  obtain ⟨_,_,hz,hz₀,hz₁,hStop⟩ := hW
  have hZ := degree_gate_third_desc (degreeGateOrderedState (x,a)) z.1 hz
  have hBoth : b.1≠a ∧ b.1≠x := by
    have hpair : b.1 ≠ min x a ∧ b.1 ≠ max x a := ⟨hZ.1,hZ.2.1⟩
    rcases le_total x a with h|h
    · rw [min_eq_left h,max_eq_right h] at hpair
      exact hpair.symm
    · rwa [min_eq_right h,max_eq_left h] at hpair
  obtain ⟨hNewA,hNewX⟩ := hBoth
  have hChild : z.2∈degreeGateFirstChildren (degreeGateOrderedState (x,a)) z.1 :=
    mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩
  have hC := degree_gate_oriented_child_sound (x,a) z hz hChild
  change degreeGateOrderedState (degreeGateOrientedNext (x,a) b)=z.2 at hC
  rw [hNext] at hC
  have hWord : degreeGateAllowedWord T (degreeGateOrderedState (a,b.1)) (some z.1) W :=
    hC.symm ▸ hStop
  have hMore : ∀ q∈degreeGateOrientedWords (a,b.1) W,q.2=true := by
    change (∀ q∈degreeGateOrientedWords (degreeGateOrientedNext (x,a) b) W,q.2=true) at hBits
    rw [hNext] at hBits
    exact hBits
  have hLink : offFreshPhysicalLink G a x b.1 := by
    refine ⟨hNewX.symm,hx,hNewA,?_,?_,?_⟩
    all_goals simp only [JSP960.BookJointSurvival.edge,canonicalEdge,List.mem_toFinset] at *
    · exact hax
    · exact hSpoke.2
    · exact hSpoke.1
  change (x::b.1::(degreeGateOrientedWords (degreeGateOrientedNext (x,a) b) W).map Prod.fst).IsChain
    (offFreshPhysicalLink G a)
  rw [hNext]
  exact List.isChain_cons_cons.mpr ⟨hLink,
    off_fresh_native_anchor_arm G T hT a W b.1 (some z.1) hNewA hSpoke.2 hWord hMore⟩

#print axioms off_fresh_native_anchor_arm
#print axioms off_fresh_native_anchor_arm_flipped
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
