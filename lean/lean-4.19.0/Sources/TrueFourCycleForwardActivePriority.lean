module

public import TrueFourCycleForwardDecodedWord
public import TrueFourCycleTrueForwardRawCap
@[expose] public section

/-! A named marked occurrence in the true active trace recovers a
specific original priority split, with the acceptance test carried
out on the fold of that exact earlier raw history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem activeTaggedDeleteTrace_split
    {I E : Type*} [DecidableEq E]
    (mark : I→SharedDeleteMark E) (G : Finset E×Finset E) (L : List I)
    (q : I) (hq : q∈activeTaggedDeleteTrace mark G L) :
    ∃ P Q,L=P++q::Q ∧
      let PState := (P.map mark).foldl commonDeleteStep G
      acceptLeft PState.1 (mark q)≠acceptRight PState.2 (mark q) := by
  induction L generalizing G with
  | nil => simp [activeTaggedDeleteTrace] at hq
  | cons z L ih =>
    have hCase : (acceptLeft G.1 (mark z)≠acceptRight G.2 (mark z) ∧ q=z) ∨
        q∈activeTaggedDeleteTrace mark (commonDeleteStep G (mark z)) L := by
      by_cases h : acceptLeft G.1 (mark z)≠acceptRight G.2 (mark z)
      · rw [activeTaggedDeleteTrace,ite_eq_left h,List.mem_cons] at hq
        exact hq.elim (fun hq => Or.inl ⟨h,hq⟩) Or.inr
      · exact Or.inr (by simpa only [activeTaggedDeleteTrace,ite_eq_right h] using hq)
    rcases hCase with ⟨h,rfl⟩|hTail
    · exact ⟨[],L,rfl,h⟩
    · obtain ⟨P,Q,hSplit,hh⟩ := ih _ hTail
      exact ⟨z::P,Q,congrArg (List.cons z) hSplit,hh⟩

theorem true_twoClockOrder_strict {d : ℕ} (i : Fin d) (x : RawTwoTape d)
    (hx : Function.Injective x) :
    (twoClockOrder i x).Pairwise (fun p q => x p<x q) := by
  have hle : (twoClockOrder i x).Pairwise (fun p q => x p≤x q) := by
    simpa only [twoClockOrder,decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun p q => decide (x p ≤ x q))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total]) (twoClockRoster i))
  have hn := (List.mergeSort_perm (twoClockRoster i) (fun u v => decide (x u≤x v))).symm.nodup
    (twoClockRoster_nodup i)
  change (twoClockOrder i x).Pairwise (· ≠ ·) at hn
  rw [List.pairwise_iff_get] at hle hn ⊢
  exact fun a b hab => lt_of_le_of_ne (hle a b hab) (fun h => hn a b hab (hx h))

theorem true_twoClockOrder_same_flags_false_copy {d : ℕ} (i : Fin d) (x : RawTwoTape d)
    (q : Fin d×Bool) (h : q∈twoClockOrder i x)
    (he : leftPriorityFlag q=rightPriorityFlag i q) : q.2=false ∧ q.1≠i := by
  have hR : q∈twoClockRoster i := (List.mergeSort_perm _ _).mem_iff.mp h
  have hP : q.1≠i := fun hp => ((twoClock_flags_disagree_exact i q hR).mpr hp) he
  exact ⟨((mem_twoClockRoster i q).mp hR).resolve_right
    (fun hq => hP (congrArg Prod.fst hq)),hP⟩

theorem forward_decoded_paid_focus {g : Graph} {os : List Offer} (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os.toFinset w.length (pivot,pivot))
    (hName : (w.map Prod.snd).Nodup) (i : Fin w.length) :
    (physicalCall (nextCall (forwardDecodedCaller B hinit pivot h i,
      forwardDecodedKey pivot h hName i))).focus=
        faceEdges (w.get i).2\{forwardDecodedPivot pivot h i} := by
  let P := actualPresentation Unit g os B hinit
  let c := forwardDecodedCaller B hinit pivot h i
  let k := forwardDecodedKey pivot h hName i
  have hCat := forwardDecodedCaller_eligible B hinit pivot h hName i
  have hC := P.childFocus c (c,k) hCat
  change physicalFocus (nextCall (c,k)).focus=faceEdges (w.get i).2\(physicalCall c).focus at hC
  rw [forwardDecodedCaller_focus B hinit pivot h i] at hC
  exact hC
end
end JSP960.TrueFourCycle
