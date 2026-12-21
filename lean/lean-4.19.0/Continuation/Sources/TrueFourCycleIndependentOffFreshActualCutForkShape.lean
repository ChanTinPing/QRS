module

public import TrueFourCycleIndependentOffFreshNativeTrimmedFork
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRepeatSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Cut k counts shared positive candidate occurrences. Their last
offer is shared, but its two chosen child resources need not agree.
Only the preceding k−1 full steps can be peeled before checking the
ordered final fork. -/
theorem off_fresh_actual_cut_positive_prefix (V W : DegreeGateWord) (k : ℕ)
    (hk : 0<k) (hCut : ∀ i,DegreeGateSharedIndex V W i↔i<k) :
    ∃ (H : DegreeGateWord) (t : Offer) (l r : Edge) (L R : DegreeGateWord),
      H.length+1=k ∧ V=H++(t,l)::L ∧ W=H++(t,r)::R := by
  have hI : k-1<k := by omega
  obtain ⟨hV,hW,hAt⟩ := (hCut (k-1)).mpr hI
  have hHead : V.take (k-1)=W.take (k-1) := congrArg Prod.fst hAt
  have hType : (V[k-1]'hV).1=(W[k-1]'hW).1 := congrArg Prod.snd hAt
  let H := V.take (k-1)
  let t := (V[k-1]'hV).1
  let l := (V[k-1]'hV).2
  let r := (W[k-1]'hW).2
  refine ⟨H,t,l,r,V.drop k,W.drop k,?_,?_,?_⟩
  · simp [H,Nat.min_eq_left hV.le]
    omega
  · conv_lhs => rw [←List.take_append_drop (k-1) V,List.drop_eq_getElem_cons hV,
      show k-1+1=k by omega]
  · conv_lhs => rw [←List.take_append_drop (k-1) W,List.drop_eq_getElem_cons hW,
      show k-1+1=k by omega,←hHead]
    have he : (W[k-1]'hW)=(t,r) := Prod.ext hType.symm rfl
    rw [he]

def offFreshFirstCandidate (W : DegreeGateWord) (τ : Offer) : Offer :=
  ((W.head?).map Prod.fst).getD τ

/-- In the zero-shared-clock cut the two actual initial candidates
differ. In the empty-arm case, freshness is needed to exclude using
the terminal triangle as the other arm's positive first clock. -/
theorem off_fresh_actual_cut_zero_split (V W : DegreeGateWord) (τ : Offer)
    (hCut : ¬DegreeGateSharedIndex V W 0) (hNe : (V,τ)≠(W,τ))
    (hFresh : ∀ z∈V++W,z.1≠τ) :
    offFreshFirstCandidate V τ≠offFreshFirstCandidate W τ := by
  cases V with
  | nil =>
      cases W with
      | nil => exact (hNe rfl).elim
      | cons w W =>
          intro he
          exact hFresh w (by simp) he.symm
  | cons v V =>
      cases W with
      | nil =>
          intro he
          exact hFresh v (by simp) he
      | cons w W =>
          intro he
          apply hCut
          exact ⟨by simp,by simp,Prod.ext rfl he⟩

#print axioms off_fresh_actual_cut_positive_prefix
#print axioms off_fresh_actual_cut_zero_split
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
