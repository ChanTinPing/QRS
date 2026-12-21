module

public import TrueFourCycleNativeFiniteCoreReplay
public import TrueFourCycleEffectiveMultiportRecurrence
@[expose] public section

/-! For a finite physical core, the actual captured recursion equals
ordinary chronological deletion on the named gate set, with
outside expiration times attached to physical resources. This bridge
also handles several competing tetrahedral gates. The only remaining
outside requirement is a single uniform lifetime criterion at the
finite cutoff, not a gate-choice or child independence hypothesis. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

private theorem effective_child_port_matches
    (hinit : ∀ T∈os,Eligible g T)
    (c : Call Root g os B) (o : Address Root g os B) (ho : o∈catalog c) :
    (physicalCall (nextCall o)).focus=faceEdges o.2.val\(physicalCall c).focus ∧
    (physicalCall (nextCall o)).parent=some o.2.val := by
  let P := actualPresentation Root g os B hinit
  exact ⟨P.childFocus c o ho,P.childParent c o ho⟩

private theorem core_call_touch (c : Call Root g os B) {a : OfferType os} :
    ¬Disjoint (faceEdges a.val) (physicalCall c).focus ↔
      ∃ e∈(physicalCall c).focus,e∈a.val.edges := by
  classical
  rw [Finset.not_disjoint_iff]
  exact ⟨fun ⟨e,he,hf⟩=>⟨e,hf,mem_faceEdges.mp he⟩,
         fun ⟨e,hf,he⟩=>⟨e,mem_faceEdges.mpr he,hf⟩⟩

set_option maxHeartbeats 1800000 in
theorem actual_finite_core_replay_chronological
    (hinit : ∀ T∈os,Eligible g T) (p : OfferType os→ℝ) (ban : Finset Offer)
    (order : List (OfferType os)) (hOrder : order.Pairwise (fun a b=>p a<p b))
    (hRoster : ∀ a,a∈order ↔ a.val∈ban)
    (live : Finset Edge) (death : Edge→ℝ)
    (routed : Set (Call Root g os B)) (good : ℝ→Prop)
    (hLive : ∀ c∈routed,(physicalCall c).focus⊆live)
    (hClosed : ∀ c∈routed, ∀ o∈catalog c,o.2.val∈ban → nextCall o∈routed)
    (hGood : ∀ o∈order,good (p o))
    (margin : ℕ)
    (hLife : ∀ k≥margin, ∀ c∈routed,∀ t,good t →
      ((timed (fun a=>p (thinType ban a.2)) catalog nextCall k
        (trimPhysicalReset ban B' c) t).2=true ↔ ∀ e∈(physicalCall c).focus,t<death e))
    (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hc : c∈routed) (ht : good t)
    (hPar : ∀ a : OfferType os,(physicalCall c).parent=some a.val → t≤p a)
    (hFuel : margin+1+(effectiveScheduledBefore p t order).length≤k) :
    actualFiniteCoreReplay (B':=B') p ban k c t=true ↔
      effectiveFocusAlive (fun a=>faceEdges a.val) p death live order (physicalCall c).focus t := by
  classical
  induction k generalizing c t with
  | zero => omega
  | succ k ih =>
    have hNum (o : Address Root g os B) (hB : o.2.val∈ban) (htime : p o.2<t) :
        margin+1+(effectiveScheduledBefore p (p o.2) order).length≤k := by
      have hLt := effectiveScheduledBefore_card_strict p order hOrder o.2 ((hRoster _).mpr hB) htime
      omega
    have hStep (o : Address Root g os B) (ho : o∈catalog c) (hB : o.2.val∈ban) (hs : p o.2<t) :
        actualFiniteCoreReplay (B':=B') p ban k (nextCall o) (p o.2)=true ↔
          effectiveFocusAlive (fun a=>faceEdges a.val) p death live order
            (faceEdges o.2.val\(physicalCall c).focus) (p o.2) := by
      obtain ⟨hPort,hParent⟩ := effective_child_port_matches hinit c o ho
      rw [←hPort]
      exact ih (nextCall o) (p o.2) (hClosed c hc o ho hB) (hGood _ ((hRoster _).mpr hB))
        (fun a ha=> (congrArg p (Subtype.ext (Option.some.inj (hParent.symm.trans ha)))).le)
        (hNum o hB hs)
    have hm : margin≤k+1 := by omega
    rw [actualFiniteCoreReplay,Bool.and_eq_true,List.all_eq_true,
        effective_focus_chronological_recursion _ p death live order _ t hOrder,
        hLife (k+1) hm c hc t ht]
    apply and_congr_right
    intro _
    constructor
    · intro hAll
      refine ⟨hLive c hc,?_⟩
      intro a ha htime hTouch hEff
      have hB := (hRoster a).mp ha
      have ho : (c,a)∈catalog c := catalog_mem.mpr ⟨rfl,by
        refine ⟨?_,(core_call_touch c).mp hTouch⟩
        intro he
        exact (not_le_of_gt htime) (hPar a he.symm)⟩
      have hb := hAll (c,a) ho
      have he := (hStep (c,a) ho hB htime).mpr hEff
      simp [hB,htime,he] at hb
    · rintro ⟨_,hNo⟩ o ho
      by_cases hb : o.2.val∈ban ∧ p o.2<t
      · have ha := (hRoster o.2).mpr hb.1
        have hTouch := (core_call_touch c).mpr (catalog_mem.mp ho).2.2
        have hF : actualFiniteCoreReplay (B':=B') p ban k (nextCall o) (p o.2)=false :=
          Bool.eq_false_iff.mpr (fun ht=>hNo o.2 ha hb.2 hTouch ((hStep o ho hb.1 hb.2).mp ht))
        simp [hb,hF]
      · simp [hb]

end
end JSP960.TrueFourCycle

