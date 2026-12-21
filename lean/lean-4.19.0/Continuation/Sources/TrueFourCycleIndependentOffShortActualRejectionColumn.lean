module

public import TrueFourCycleIndependentOffShortActualRootRelaxationWords
public import TrueFourCycleIndependentOffShortActualLocalPortProjection
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Pay the genuine first-old list from bf021884 across *all* original
roots. The folded enrollment word determines its original endpoint,
so this injection is directly on the real word list, not on a new
randomness model or on a separately stopped host. -/
theorem off_short_actual_rejected_real_word_column
    (N d a b B J k : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let s := offShortActualLocalStart N d a b G p
    (∑ e : CutEdge G,
      ((offShortTrueBackToRoot hw e k s).filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ¬∀ i,¬offFreshActualBadLabelAt s W i)).card) ≤
      (offShortActualLocalRejectedWords N d a b G p k).card := by
  intro T hw s
  let A (e : CutEdge G) := (offShortTrueBackToRoot hw e k s).filter
    (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧ ¬∀ i,¬offFreshActualBadLabelAt s W i)
  let D := (Finset.univ : Finset (CutEdge G)).sigma A
  let R := offShortActualLocalRejectedWords N d a b G p k
  let F (x : D) : R := ⟨x.val.2,by
    have hx := (Finset.mem_filter.mp (Finset.mem_sigma.mp x.property).2)
    obtain ⟨hLen,hLeg,_⟩ := off_short_true_back_to_root_legal hw x.val.1 k s x.val.2 hx.1
    obtain ⟨i,hi⟩ := not_forall.mp hx.2.2.2
    exact off_short_actual_local_rejected_words_spec N d a b G p x.val.2 k hLen hLeg
      ⟨i,by rw [←hLen]; exact off_short_old_label_lt_length _ _ _ (not_not.mp hi),not_not.mp hi⟩⟩
  have hInj : Function.Injective F := by
    intro x y h
    have hW : x.val.2=y.val.2 := congrArg Subtype.val h
    have hx := (off_short_true_back_to_root_legal hw x.val.1 k s x.val.2
      (Finset.mem_filter.mp (Finset.mem_sigma.mp x.property).2).1).2.2
    have hy := (off_short_true_back_to_root_legal hw y.val.1 k s y.val.2
      (Finset.mem_filter.mp (Finset.mem_sigma.mp y.property).2).1).2.2
    have he : x.val.1=y.val.1 := hx.symm.trans ((congrArg
      (fun w=> (w.foldl offFreshShortBackwardEnroll s).1) hW).trans hy)
    apply Subtype.ext
    exact Sigma.ext he (heq_of_eq hW)
  have hC := Fintype.card_le_of_injective F hInj
  simpa only [Fintype.card_coe,D,Finset.card_sigma,R,A] using hC

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
