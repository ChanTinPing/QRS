module

public import TrueFourCycleNativeLateTrueStoppedScope
public import TrueFourCycleNativeLateFailedEffectiveChart
public import TrueFourCycleNativeLateDeepPrivateBank
@[expose] public section

/-! Actual six-phase stopped cell, exterior pivot case. The
brace, its two paths, its read-only old record and the remaining
paid private arm are tied to the same master tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 6500000 in
theorem actual_six_failed_brace_has_full_left_replica_deep_bank
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : q+q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hRoot : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) (x : ScopeKeys g os B ban Bool→ℝ) :
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let jobs := Js.map (fromScopedStage seed ban x)
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (∃ z,(V.run x).2=.inr z) →
    (∀ j : Fin jobs.length,¬RawReach jobs[j.val].get catalog nextCall q
      jobs[j.val].root jobs[j.val].cutoff) →
    (∀ j s,¬RawReach (masterScoreSelector x s∘key) cat next q (.inl (r j)) (t j)) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ (b : ℕ) (j : Fin 3) (Z₀ : ScopedActiveRoute ban x u q (r 0) (t 0))
      (Z₁ : ScopedActiveRoute ban x u q (r j) (t j)),
      let W := routedPrivateMembers ban Z₀.path
      let w := addressGateWord p
      j≠0 ∧ (∀ v,v≠u→Z₀.sx v=false) ∧ b≤w.length ∧ W.length=w.length ∧
      W=routedPrivateMembers ban Z₁.path ∧
      (0<b → OldPrivateReadWord seed ban e (V.run x).1 (w.take b)) ∧
      (∀ z∈(V.queryProgram.run x).1,z∈outsideSelectedPrivateCones ban (latePrivateEntrance e p b)) ∧
      (∀ i : Fin W.length,b < i.val → W[i.val].2 ≠ p →
        let a := W[i.val].2
        let c := attachCallTag e (nextCall a)
        let v := w.take (b+1)
        (e,v)∈latePrivateEntrance e p b ∧
        v<+:word (attachAddressTag e a) ∧ v<+:callStem c ∧
        c.history.back.length+q≤B ∧ callStem c<+:w ∧
        privateRowPass (retainedSideCatalog {w} c) q (x (.inr (e,a),Z₀.sx (.inr (e,a))))
          (fun r=>x (taggedAttachmentScopeEmbedding ban
            (r,Z₀.sx (.inr (r.1.root,unitAddressOfTagged r)))))) := by
  classical
  intro u raw num Js jobs P guard V f key cat next _ hRaw hRouted hBrace
  have hPair := actual_three_root_brace_has_two_scoped_active_routes ban x num (num u) q r t hBrace
  rw [Equiv.symm_apply_apply] at hPair
  obtain ⟨j,hj,⟨Z₀,hZ₀⟩,⟨Z₁,_⟩⟩ := hPair
  have hFull (a : EffectiveScopedBase g os B ban) (ha : a≠u) : Z₀.sx a=false := by
    have hNum : num a≠num u := fun h=>ha (num.injective h)
    rcases hZ₀ with h|h
    · rw [h.1]
      simp [scopedFullSelector,hNum]
    · rw [h.1]
      simp [scopedFullSelector,hNum]
  have hQ : q≤B := by omega
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hh (i : Fin 3) (Z : ScopedActiveRoute ban x u q (r i) (t i)) :
      routedPrivateMembers ban Z.path=decodePrivateRoute e (rootCall () {e}) (addressGateWord p) := by
    have hRoute := actual_named_route_private_suffix_decodes_from_tag_and_word hw ban q hQ
      (r i) (hSup i) (t i) _ _ e p Z.path Z.route
    have hWord := routed_private_pivot_word_is_unique_from_any_named_start hw ban q hQ
      (r i) (hSup i) (t i) _ _ e p Z.path Z.route
    exact hRoute.trans (congrArg (decodePrivateRoute e (rootCall () {e})) hWord)
  have hJs : jobs=List.ofFn (sixScopedPhysicalJob seed ban phys (raw u) r t x) :=
    six_grouped_jobs_eq_physical_jobs seed ban phys (raw u) r t x
  have hShape : ∀ J∈jobs,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] := by
    intro J hJ
    rw [hJs] at hJ
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨hRoot (sixSelectorRoot j),hStart (sixSelectorRoot j)⟩
  have hStages : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] := by
    intro J hJ
    exact hShape _ (List.mem_map.mpr ⟨J,hJ,rfl⟩)
  have hSeen : ∀ J∈jobs,coversFocus seen (physicalCall J.root).focus := by
    intro J hJ a ha
    have hA : a∈within seen g.toFinset := hAll.symm ▸ (hShape J hJ).1 ha
    exact (Finset.mem_filter.mp hA).2
  have hPre : (V.run x).1<+:mixedTrace P q jobs :=
    true_answer_sweep_stop_is_prefix_of_physical_jobs hinit seed ban q Js guard x
  obtain ⟨b,hb,hLen,hFrontier,_,hUnread,hPay,_⟩ := actual_mixed_stop_private_arm_old_and_fresh_paid hinit
    seed seen ban q hQ jobs hSeen hShape hRaw (V.run x).1 hPre x Z₀.sx Z₀.sy e p Z₀.agree
    q q (by omega) hCap (r 0) (hSup 0) (t 0) Z₀.path
    (hRouted 0 Z₀.sx) (hRouted 0 Z₀.sy) Z₀.route
  refine ⟨b,j,Z₀,Z₁,hj,hFull,hb,hLen,(hh 0 Z₀).trans (hh j Z₁).symm,hFrontier,?_,hPay⟩
  exact true_answer_sweep_private_cones_unread hinit seed seen ban q Js
    (fun z hz=>(hStages z hz).1) (fun z hz=>(hStages z hz).2)
    (fun z hz=>by rw [(hStages z hz).2,List.length_nil,Nat.add_zero]; exact hQ) hAll
    x (latePrivateEntrance e p b) (fun a v h=>(hUnread a v h).1)
    (fun a v h=>(hUnread a v h).2)

end
end JSP960.TrueFourCycle
