module

public import TrueFourCycleNativeLateClockPrefixAncestors
public import TrueFourCycleNativeScopedAnnotated
public import TrueFourCycleNativeAppendedMarkerBlocks
@[expose] public section

/-! A same-type equality for the actual logical getters. It is
proved on their stopped phase reads using the exact scope key;
there is no extension to the unseen part of the analogue tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 6400000 in
theorem actual_old_logical_scopes_agree_on_same_type_in_each_retained_phase
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B) (hB : 0<B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (x : ScopeKeys g os B ban Rep→ℝ)
    (select : Fin Js.length→Offer→Rep)
    (hGetter : ∀ (j : Fin Js.length) o,
        Js[j.val].get o=x (predictableScopedReplayClock seed ban o (select j o.2.val)))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hStart : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅) :
    ∀ (j : Fin Js.length) c d a b,
      let part := cutMixedJobBlocks (actualPresentation Root g os B hinit) D Js old.length j
      Action.read c a∈part → Action.read d b∈part → a.2=b.2 → Js[j.val].get a=Js[j.val].get b := by
  classical
  let P := actualPresentation Root g os B hinit
  let roots := Set.range (fun j : Fin Js.length=>Js[j.val].root)
  have hCover (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈Js) :
      coversFocus seen (physicalCall J.root).focus := by
    intro e he
    have h := hAll.symm ▸ hRoot J hJ he
    exact (Finset.mem_filter.mp h).2
  have hPart := actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hCover _ (List.getElem_mem j.isLt))
  have hC : Chronology P seen old := by
    obtain ⟨a,ha⟩ := hOld
    exact (ha ▸ mixedTrace_chronology P D Js seen hCover).prefix P
  have hCa : Causal nextCall (roots,∅) old := by
    obtain ⟨a,ha⟩ := hOld
    have hFull : Causal P.next (roots,∅) (mixedTrace P D Js) :=
      mixedTrace_causal P D Js (roots,∅) (fun J hJ=>by
        obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hJ
        exact ⟨⟨i,hi⟩,congrArg MixedJob.root hEq⟩)
    exact (ha ▸ hFull).prefix
  have hRS : ∀ c∈roots,(physicalCall c).focus⊆seed := by
    rintro c ⟨j,rfl⟩
    exact hRoot _ (List.getElem_mem j.isLt)
  intro j c d a b part ha hb hEq
  let J := Js[j.val]
  have hIn : part⊆old := fun u hu=>(hPart.1 u).mpr ⟨j,hu⟩
  have hLocal := hPart.2.2.2 j
  have hHere := hRoot J (List.getElem_mem j.isLt)
  have hW := hStart J (List.getElem_mem j.isLt)
  have hDepth : ∀ c o,Action.invoke c o∈part → c.history.back.length<B := by
    intro c o ho
    have h := actual_timed_invoked_history_lt_start_add_fuel J.get D J.root J.cutoff
      ((hPart.2.1 j).subset ho)
    rw [hW.1,List.length_nil,Nat.add_zero] at h
    exact h.trans_le hD
  have hClock := (actual_old_equal_raw_keys_have_equal_predictable_keys hinit hC hCa hIn hIn
    hCanon hAll hRS ban hBan hClean J.root J.root hHere hHere hW hW hLocal hLocal hB hDepth hDepth
    ha hb (select j a.2.val) (select j b.2.val)).mpr (by rw [hEq])
  rw [hGetter,hGetter,hClock]

end
end JSP960.TrueFourCycle

