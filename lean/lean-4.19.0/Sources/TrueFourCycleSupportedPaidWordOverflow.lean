module

public import TrueFourCycleTwoSupportedTerminalWord
public import TrueFourCycleNativeTerminalFourJobs
public import TrueFourCycleNativePaidBirthLog
public import TrueFourCycleBackwardPivotInvocation
@[expose] public section

/-! The supported physical forward word injects its whole enrolled
label set into the four original terminal sweeps. The extra count
therefore cannot be larger, even though first births may be in a
different order in these two compilations. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem forward_tip_includes_actual_letter (pivot : Offer) (L : List Offer) :
    forwardTip pivot L=pivot ∨ forwardTip pivot L∈L := by
  induction L generalizing pivot with
  | nil => exact Or.inl rfl
  | cons T L ih =>
    change forwardTip T L=pivot ∨ forwardTip T L∈T::L
    rcases ih T with h|h
    · exact Or.inr (h.symm ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem forward_projection_label_member (w : List (ForwardArm×Offer)) (T : Offer) (hm : T∈forwardLeftProjection w ∨ T∈forwardRightProjection w) :
    T∈w.map Prod.snd := by
  induction w with
  | nil => cases hm <;> contradiction
  | cons a w ih =>
    obtain ⟨arm,U⟩ := a
    cases arm with
    | left =>
      rcases hm with h|h
      · rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (Or.inl h))
      · exact List.mem_cons_of_mem _ (ih (Or.inr h))
    | right =>
      rcases hm with h|h
      · exact List.mem_cons_of_mem _ (ih (Or.inl h))
      · rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (Or.inr h))
    | both =>
      rcases hm with h|h
      · rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (Or.inl h))
      · rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (Or.inr h))

set_option maxHeartbeats 2600000 in
theorem supported_paid_word_extra_le_four_terminal
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (B k : ℕ) (e f : HostEdge g) (hGood : f.val∉forwardBadPartner os.toFinset e.val)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2)
    (hSeen : 3≤(terminalSeen e f).card)
    (w : List (ForwardArm×Offer)) (W : NativeForwardWord os label i w)
    (hCharge : (e.val,f.val)∈forwardWordCharged (label i).val w)
    (hSeedPivot :
      let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
      ∃ b,(label i).val∈invocationCode stamp (timed (twoRawForwardGetter (label i).val r b)
        catalog nextCall k (nativeTerminalRoot B e) (2:ℝ)).1)
    (hSupport :
      let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
      let scanAt := fun (v : HostEdge g) b =>
        (timed (twoRawForwardGetter (label i).val r b) catalog nextCall k (nativeTerminalRoot B v) (2:ℝ)).1
      ∀ j : Fin w.length,
        let b := W.world B hinit k r j
        let run := (timed (twoRawForwardGetter (label i).val r b) catalog
          nextCall k (nextCall (W.caller B hinit j,W.key j)) (r (W.key j,false))).1
        ∃ v : HostEdge g,(v=e ∨ v=f) ∧
          (W.key j).val∈invocationCode stamp (scanAt v b) ∧
          invocationCode stamp run⊆invocationCode stamp (scanAt v b)) :
    let P := actualPresentation Unit g os B hinit
    let J := actualFourTerminalJobs (label i).val (nativeFin2Tape r) (nativeTerminalRoot B e) (nativeTerminalRoot B f) 2
    (W.extras B hinit k (faceVerts (label i).val) r).card+1 ≤
      (extraSnapshot P {e.val,f.val} (terminalSeen e f) (mixedTrace P k J)).card := by
  classical
  intro P J
  let pivot := (label i).val
  let S := faceVerts pivot
  let F := forwardPaidCompilation P k (W.actualNames B hinit k r)
  let q := mixedTrace P k J
  let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
  let G := terminalSeen e f
  have hMF (v : HostEdge g) (hv : v=e ∨ v=f) (b : Bool) :
      nativeTerminalJob (B:=B) pivot r v b∈J := by
    rw [show J=_ from native_four_terminal_jobs_exact pivot r e f]
    rcases hv with rfl|rfl <;> cases b <;> simp
  have hSub (v : HostEdge g) (hv : v=e ∨ v=f) (b : Bool) :
      (timed (twoRawForwardGetter pivot r b) catalog nextCall k (nativeTerminalRoot B v) (2:ℝ)).1 ⊆ q :=
    (mixed_job_trace_sublist P k J (nativeTerminalJob pivot r v b) (hMF v hv b)).subset
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun u hu => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) u (mem_faceEdges.mp hu))
  have hSeedF := NativeForwardWord.actual_forward_seed_is_inside (label:=label) (i:=i) hinit
  have hSeedB := terminal_seed_is_inside e f
  have hReady := W.actual_names_ready B hinit k r
  have hChrF := forward_paid_compilation_chronology P k S (W.actualNames B hinit k r) hReady
  have hChrB : Chronology P G q := by
    apply mixedTrace_chronology P k J G
    intro Y hY
    rw [show J=_ from native_four_terminal_jobs_exact pivot r e f] at hY
    have hCov := terminal_focus_covered (os:=os) (B:=B) e f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hY
    rcases hY with rfl|rfl|rfl|rfl
    · exact hCov.1
    · exact hCov.1
    · exact hCov.2
    · exact hCov.2
  have hSE : S⊆advance P G q := by
    obtain ⟨b,hB⟩ := hSeedPivot
    have hP := invocationCode_mem_mono stamp (hSub e (Or.inl rfl) b) hB
    obtain ⟨⟨c,o⟩,hO,he⟩ := List.mem_map.mp hP
    change P.kind o=pivot at he
    change faceVerts pivot⊆advance P G q
    rw [←he]
    exact (hChrB.invoked_face_known P (mem_invocations_iff.mp hO)).2
  have hLabel : advance P S F⊆advance P G q := by
    apply actual_enrollment_inclusion_from_invoked_labels P P hChrF hChrB hSE
    intro c o hO
    apply Or.inl
    obtain ⟨A,hA,hX⟩ := List.mem_flatMap.mp hO
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
    let b := W.world B hinit k r j
    let Y : ForwardPaidJob (Address Unit g os B) (Call Unit g os B) :=
      mixedForwardNamedJob W.key (W.caller B hinit)
        (fun a => twoRawForwardGetter pivot r (W.world B hinit k r a)) j
    change Action.invoke c o∈forwardPaidBlock P k Y at hX
    have hClock : Y.get Y.offer=r (W.key j,false) :=
      twoRawForwardGetter_off_gate pivot r b _ (W.key_away j)
    obtain ⟨v,hV,hPaid,hPrivate⟩ := hSupport j
    have hAll := invocationCode_mem_mono stamp (hSub v hV b)
    simp only [forwardPaidBlock,List.mem_cons] at hX
    rcases hX with hBad|hHead|hTail
    · cases hBad
    · have ho := (Action.invoke.inj hHead).2
      change o=(W.caller B hinit j,W.key j) at ho
      subst o
      exact hAll hPaid
    · have hT : P.kind o∈invocationCode stamp
          (timed (twoRawForwardGetter pivot r b) catalog nextCall k
            (nextCall (W.caller B hinit j,W.key j)) (r (W.key j,false))).1 := by
        rw [←hClock]
        exact List.mem_map.mpr ⟨(c,o),mem_invocations_iff.mpr hTail,rfl⟩
      exact hAll (hPrivate hT)
  have hTips (A : List Offer) (hA : A=forwardLeftProjection w ∨ A=forwardRightProjection w) :
      faceVerts (forwardTip pivot A)⊆advance P S F := by
    rcases forward_tip_includes_actual_letter pivot A with h|h
    · rw [h]
      exact advance_extends P S F
    · apply W.actual_paid_enrolled_contains_named_faces B hinit k r _
      apply forward_projection_label_member
      rcases hA with hA|hA
      · exact Or.inl (hA ▸ h)
      · exact Or.inr (hA ▸ h)
  obtain ⟨he,hf⟩ := Finset.mem_product.mp hCharge
  have he' := face_edge_endpoints he
  have hf' := face_edge_endpoints hf
  have hLeft := hTips (forwardLeftProjection w) (Or.inl rfl)
  have hRight := hTips (forwardRightProjection w) (Or.inr rfl)
  have hInitB : G⊆advance P S F := by
    intro u hu
    change u∈terminalSeen e f at hu
    simp only [terminalSeen,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact hLeft he'.1
    · exact hLeft he'.2
    · exact hRight hf'.1
    · exact hRight hf'.2
  let LF := hChrF.birthLog P hHost hCanon hSeedF
  let LB := hChrB.birthLog P hHost hCanon hSeedB
  have hLF : LF.enrolled=advance P S F := hChrF.birthLog_enrolled P hHost hCanon hSeedF
  have hLB : LB.enrolled=advance P G q := hChrB.birthLog_enrolled P hHost hCanon hSeedB
  have hI : LB.initial⊆LF.enrolled := by
    rw [hLF]
    exact hInitB
  have hL : LF.enrolled⊆LB.enrolled := by rw [hLF,hLB]; exact hLabel
  have hComp := birth_log_excess_compare LF LB rfl hI hL
  have hSeedC : ({e.val,f.val} : Finset Edge).card=2 := by
    have hne : e.val≠f.val := fun h => hGood
      ((forwardBadPartner_mem _ _ _).mpr (Or.inl h.symm))
    simp [hne]
  change LF.extra.card+(faceEdges pivot).card+2*G.card ≤
    LB.extra.card+({e.val,f.val} : Finset Edge).card+2*S.card at hComp
  rw [faceEdges_card,faceVerts_card,hSeedC] at hComp
  change (extraSnapshot P (faceEdges pivot) S F).card+1≤(extraSnapshot P {e.val,f.val} G q).card
  rw [hChrF.extraSnapshot_eq P hHost hCanon hSeedF,hChrB.extraSnapshot_eq P hHost hCanon hSeedB]
  change LF.extra.card+1≤LB.extra.card
  change 3≤G.card at hSeen
  omega

end
end JSP960.TrueFourCycle
