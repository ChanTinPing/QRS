module

public import TrueFourCycleForwardNativeClocks
public import TrueFourCycleForwardMixedCalibration
@[expose] public section

/-! Project a real pair of discrepant ancestry chains onto the fixed
physical alphabet. A nonpivot active resource is always the unique
false-copy occurrence; the common stem is encoded only once. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem native_forward_charged_word
    {g : Graph} {os : List Offer} {d : ℕ} (label : Fin d ≃ OfferType os)
    (i : Fin d) (r : OfferType os×Bool→ℝ) (hr : Function.Injective r)
    (k : ℕ)
    (hRaw : ¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r false) k)
    (edge₁ edge₂ : Edge) :
    let x := nativeForwardClock label r
    let lab := fun j => (label j).val
    let L := trueResampleSchedule lab i x
    let A := actualActiveDeleteTrace (g.toFinset,g.toFinset) L
    edge₁∈usedDeleteFaces A → edge₂∈usedDeleteFaces A →
    ∃ w : List (ForwardArm×Offer),w.length≤2*k ∧
      w∈forwardWordChoices os.toFinset w.length ((label i).val,(label i).val) ∧
      (edge₁,edge₂)∈forwardWordCharged (label i).val w ∧
      (w.map Prod.snd).Nodup ∧
      w.Pairwise (fun a b => nativeForwardPriority label i r false a.2<nativeForwardPriority label i r false b.2) ∧
      (∀ a∈w,a.2≠(label i).val) ∧
      (∀ a∈w,∃ q∈activeTaggedDeleteTrace (trueFlaggedMark lab i)
        (g.toFinset,g.toFinset) (twoClockOrder i x),lab q.1=a.2) := by
  classical
  intro x lab L A h₁ h₂
  let H := g.toFinset
  let mark := trueFlaggedMark lab i
  let raw := twoClockOrder i x
  let tag (a : Fin A.length) := tagActiveOrdinal mark (H,H) raw a
  let typ (a : Fin A.length) := lab (tag a).1
  let p := nativeForwardPriority label i r false
  have hMatches (a : Fin A.length) : mark (tag a)=A.get a :=
    tagActiveOrdinal_matches mark (H,H) raw a
  have hPhysical (a : Fin A.length) : faceEdges (typ a)=(A.get a).faces := by
    rw [←hMatches a]
    rfl
  have hRawOf (a : Fin A.length) : tag a∈raw := tagActiveOrdinal_mem mark (H,H) raw a
  have hPivot (a : Fin A.length) (h : (A.get a).onLeft≠(A.get a).onRight) :
      typ a=(label i).val := by
    have hh : leftPriorityFlag (tag a)≠rightPriorityFlag i (tag a) := by
      rw [←hMatches a] at h
      exact h
    have hR : tag a∈twoClockRoster i := (List.mergeSort_perm _ _).mem_iff.mp (hRawOf a)
    exact congrArg lab ((twoClock_flags_disagree_exact i (tag a) hR).mp hh)
  have hCommon (a : Fin A.length) (h : (A.get a).onLeft=(A.get a).onRight) :
      (tag a).2=false ∧ (tag a).1≠i := by
    rw [←hMatches a] at h
    exact true_twoClockOrder_same_flags_false_copy i x (tag a) (hRawOf a) h
  have hAway (a : Fin A.length) (h : (A.get a).onLeft=(A.get a).onRight) :
      typ a≠(label i).val := fun he => (hCommon a h).2 (label.injective (Subtype.ext he))
  have hClock (a : Fin A.length) (h : (A.get a).onLeft=(A.get a).onRight) :
      p (typ a)=x (tag a) := by
    change nativeForwardPriority label i r false (label (tag a).1).val=r (label (tag a).1,(tag a).2)
    rw [nativeForwardPriority_key,(hCommon a h).1]
    rfl
  have hChron (a b : Fin A.length) (hab : a < b)
      (hA : (A.get a).onLeft=(A.get a).onRight) (hB : (A.get b).onLeft=(A.get b).onRight) :
      p (typ a)<p (typ b) := by
    rw [hClock a hA,hClock b hB]
    exact tagActiveOrdinal_ascending mark (H,H) raw (fun u v => x u<x v)
      (true_twoClockOrder_strict i x (nativeForwardClock_injective label r hr)) a b hab
  obtain ⟨U,hU,hEU⟩ := (mem_used_delete_faces _ _).mp h₁
  obtain ⟨V,hV,hEV⟩ := (mem_used_delete_faces _ _).mp h₂
  obtain ⟨iu,hiu,hIU⟩ := List.mem_iff_getElem.mp hU
  obtain ⟨iv,hiv,hIV⟩ := List.mem_iff_getElem.mp hV
  let u : Fin A.length := ⟨iu,hiu⟩
  let v : Fin A.length := ⟨iv,hiv⟩
  have hHost (j : Fin A.length) : typ j∈os.toFinset := (label (tag j).1).property
  obtain ⟨w,hW,hWL,hWR,hN,hOrd,hM,hOff⟩ :=
    actual_forward_chronological_word H L (label i).val typ hPhysical hPivot
      os.toFinset hHost p u v hChron hAway
  have hLen (j : Fin A.length) : (commonForwardPath H L j).length≤k := by
    have hRawCap := actual_forward_ancestry_under_original_raw_cap H lab i x
      (nativeForwardClock_injective label r hr) os.toFinset (fun j => (label j).property) p
      (fun j => (nativeForwardPriority_key label i r false j).trans (by rfl)) hRaw j
    exact (List.length_filter_le _ _).trans hRawCap
  have hCap := forward_word_length_le_projected_sum w
  rw [hWL,hWR,List.length_map,List.length_map] at hCap
  refine ⟨w,hCap.trans (by have := hLen u; have := hLen v; omega),hW,?_,hN,hOrd,hOff,?_⟩
  · apply Finset.mem_product.mpr
    rw [hWL,hWR,(actual_forward_common_path_links H L _ typ hPhysical hPivot u).2,
      (actual_forward_common_path_links H L _ typ hPhysical hPivot v).2,hPhysical,hPhysical]
    change edge₁∈(A.get u).faces ∧ edge₂∈(A.get v).faces
    have hu : A.get u=U := hIU
    have hv : A.get v=V := hIV
    rw [hu,hv]
    exact ⟨hEU,hEV⟩
  · intro a ha
    obtain ⟨j,hj,_⟩ := hM a ha
    exact ⟨tag j,List.get_mem _ _,hj⟩

end
end JSP960.TrueFourCycle
