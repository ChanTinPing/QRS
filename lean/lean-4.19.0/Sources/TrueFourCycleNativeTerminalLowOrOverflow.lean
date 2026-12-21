module

public import TrueFourCycleSupportedPaidWordOverflow
@[expose] public section

/-! Deterministic dichotomy on the original raw clock pair:
two separated final discrepancies either have one bounded paid word
or force the four terminal queries to overflow. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem separated_terminal_seen_ge_three {g : Graph} (e f : HostEdge g)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2) (hNe : e.val≠f.val) :
    3≤(terminalSeen e f).card := by
  classical
  let p := e.val.1
  let q := e.val.2
  have hep : p<q := hCanon _ e.property
  have hfp : f.val.1<f.val.2 := hCanon _ f.property
  have hX : ∃ z∈terminalSeen e f,z≠p ∧ z≠q := by
    by_contra! hX
    have h1 := hX f.val.1 (by simp [terminalSeen])
    have h2 := hX f.val.2 (by simp [terminalSeen])
    have hf1 : f.val.1=p ∨ f.val.1=q := by tauto
    have hf2 : f.val.2=p ∨ f.val.2=q := by tauto
    apply hNe
    rcases hf1 with c|c <;> rcases hf2 with d|d
    · omega
    · exact Prod.ext c.symm d.symm
    · omega
    · omega
  obtain ⟨z,hz,hzp,hzq⟩ := hX
  have hSub : ({z,p,q}:Finset ℕ)⊆terminalSeen e f := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact hz
    · simp [p,terminalSeen]
    · simp [q,terminalSeen]
  have hC := Finset.card_le_card hSub
  simpa [Finset.card_insert_of_not_mem,hzp,hzq,hep.ne] using hC

theorem native_forward_raw_selected {os : List Offer} {d : ℕ}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) (b : Bool) :
    nativeForwardPriority label i r b=rawReplicaPriority os (nativeFin2Tape r)
      (fun T => if b && decide (T=(label i).val) then 1 else 0) := by
  funext T
  by_cases h : T∈os.toFinset
  · let a : OfferType os := ⟨T,h⟩
    change nativeForwardPriority label i r b a.val=rawReplicaPriority os (nativeFin2Tape r) _ a.val
    rw [nativeForwardPriority_atom,rawReplicaPriority_on_type]
    by_cases hh : a.val=(label i).val <;> cases b <;> simp [nativeFin2Tape,hh]
  · simp [nativeForwardPriority,forwardNamedPrio,rawReplicaPriority,h]

def nativeTerminalFourExtra {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (B k : ℕ) (e f : HostEdge g) (r : OfferType os×Bool→ℝ) : ℕ :=
  let P := actualPresentation Unit g os B hinit
  (extraSnapshot P {e.val,f.val} (terminalSeen e f) (mixedTrace P k
      (actualFourTerminalJobs (label i).val (nativeFin2Tape r)
        (nativeTerminalRoot B e) (nativeTerminalRoot B f) 2))).card

theorem native_terminal_two_discrepancies_low_or_overflow
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (hU : ∀ q,r q∈Icc (0:ℝ) 1) (B k : ℕ)
    (hRaw : ∀ pick : Offer→Fin 2,
      ¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os (nativeFin2Tape r) pick) k)
    (e f : HostEdge g) (hGood : f.val∉forwardBadPartner os.toFinset e.val)
    (he : nativeTerminalDiscrepant label i r e) (hf : nativeTerminalDiscrepant label i r f)
    (ξ : ℕ) :
    ξ+2≤nativeTerminalFourExtra hinit label i B k e f r ∨
    ∃ w : List (ForwardArm×Offer),w.length≤2*k ∧
      (e.val,f.val)∈forwardWordCharged (label i).val w ∧
      ∃ W : NativeForwardWord os label i w,
        r∈W.event B hinit k (faceVerts (label i).val) ξ := by
  by_cases hBig : ξ+2≤nativeTerminalFourExtra hinit label i B k e f r
  · exact Or.inl hBig
  · apply Or.inr
    have hRaw' (b : Bool) : ¬rawOfferWalkWithin os.toFinset
        (nativeForwardPriority label i r b) k := by
      rw [native_forward_raw_selected]
      exact hRaw _
    obtain ⟨w,hLen,hC,W,hAct,hPrio,hSup⟩ :=
      two_native_terminal_differences_have_supported_paid_word hinit hg ho label i r hr
        (fun q => (hU q).2) B k hRaw' e f he hf
    have hNe : e.val≠f.val := fun h =>
      hGood ((forwardBadPartner_mem _ _ _).mpr (Or.inl h.symm))
    have hS := separated_terminal_seen_ge_three e f hCanon hNe
    have hPivot := native_edge_terminal_tapes_enter_the_pivot hinit hg ho label i r hr
      (fun q => (hU q).2) B k hRaw' e he
    have hLe := supported_paid_word_extra_le_four_terminal hinit label i r B k e f hGood
      hCanon hS w W hC hPivot hSup
    change (W.extras B hinit k (faceVerts (label i).val) r).card+1 ≤
      nativeTerminalFourExtra hinit label i B k e f r at hLe
    exact ⟨w,hLen,hC,W,hr,hU,hRaw',hPrio,hAct,by omega⟩

end
end JSP960.TrueFourCycle

