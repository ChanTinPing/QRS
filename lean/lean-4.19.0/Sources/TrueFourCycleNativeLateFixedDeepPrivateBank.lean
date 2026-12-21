module

public import TrueFourCycleNativeLateDeepPrivateBank
public import TrueFourCycleNativeLateActualDeepFullReplica
@[expose] public section

/-! From one actual full active leg, the whole deep private bank
is the deterministic list obtained by decoding the suffix.
No choice of selector, caller, or word order is left per row. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

@[simp] theorem length_decodePrivateRoute_native
    (e : HostEdge g) (c : Call Unit g os B) (w : List (OfferType os)) :
    (decodePrivateRoute e c w).length=w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih => simp only [decodePrivateRoute,List.length_cons,ih]

theorem decoded_private_catalogue_words_have_supported_rows
    (e : HostEdge g) (c : Call Unit g os B) (hc : supportedFocus c)
    (w : List (OfferType os))
    (h : w∈boundedCatalogueWords catalog nextCall Prod.snd c w.length) :
    ∀ a∈decodePrivateRoute e c w,a.2∈catalog a.2.1 ∧ supportedFocus a.2.1 := by
  classical
  induction w generalizing c with
  | nil => simp [decodePrivateRoute]
  | cons T w ih =>
    simp only [List.length_cons,boundedCatalogueWords,Finset.mem_biUnion,List.mem_toFinset,Finset.mem_image] at h
    obtain ⟨a,ha,v,hv,he⟩ := h
    obtain ⟨hT,rfl⟩ := List.cons.inj he
    have haEq : a=(c,T) := Prod.ext (catalog_mem.mp ha).1 hT
    subst a
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨ha,hc⟩
    · exact ih _ (eager_child_supported _ _) hv _ hb

def canonicalDeepPrivateAddress (ban : Finset Offer) (e : HostEdge g) (l : ℕ)
    (w : List (OfferType (trimOffers os ban))) (i : ↑(deepPrivateSlots l w.length)) :
    Address Unit g (trimOffers os ban) B :=
  let W := decodePrivateRoute e (rootCall (L:=B) () {e}) w
  W[i.val.val]'(by rw [length_decodePrivateRoute_native]; exact i.val.isLt) |>.2

set_option maxHeartbeats 8500000 in
theorem actual_full_leg_has_fixed_deep_private_rows
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hQ : q≤B) (r : Call Root g os B) (hr : supportedFocus r) (s : ℝ)
    (x : ScopeKeys g os B ban Bool→ℝ) (hX : Function.Injective x)
    (Z : ScopedActiveRoute ban x (.inr (e,p)) q r s)
    (hSelector : ∀ v,v≠(.inr (e,p) : EffectiveScopedBase g os B ban)→Z.sx v=false)
    (l : ℕ) :
    let w := addressGateWord p
    let W := routedPrivateMembers ban Z.path
    (∀ i : Fin W.length,l < i.val → W[i.val].2≠p →
      let a := W[i.val].2
      let c := attachCallTag e (nextCall a)
      let v := w.take (l+1)
      (e,v)∈latePrivateEntrance e p l ∧
      v<+:word (attachAddressTag e a) ∧ v<+:callStem c ∧
      c.history.back.length+q≤B ∧ callStem c<+:w ∧
      privateRowPass (retainedSideCatalog {w} c) q (x (.inr (e,a),Z.sx (.inr (e,a))))
        (fun u=>x (taggedAttachmentScopeEmbedding ban
          (u,Z.sx (.inr (u.1.root,unitAddressOfTagged u)))))) →
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let pin (i : K) : ScopeKeys g os B ban Bool := (.inr (e,a i),false)
    (∀ i : K, a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
      (callStem (nextCall (a i))).length=i.val.val+1 ∧
      let c := attachCallTag e (nextCall (a i))
      let v := w.take (l+1)
      (e,v)∈latePrivateEntrance e p l ∧
      v<+:addressGateWord (a i) ∧ v<+:callStem c ∧
      c.history.back.length+q≤B ∧ callStem c<+:w ∧
      privateRowPass (retainedSideCatalog {w} c) q (x (pin i))
        (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))) ∧
    Function.Injective pin ∧
    ∀ i j : K,i.val.val<j.val.val→x (pin j)<x (pin i) := by
  classical
  intro w W hPay K a pin
  have hWord := routed_private_pivot_word_is_unique_from_any_named_start hw ban q hQ r hr s _ _ e p Z.path Z.route
  let c₀ : Call Unit g (trimOffers os ban) B := rootCall () {e}
  have hc₀ : supportedFocus c₀ := by change ({e}:Finset (HostEdge g)).card≤1; simp
  have hCat := named_start_private_word_is_actual_catalogue_word hw ban q r hr s _ _ e p Z.path Z.route hQ
  dsimp only at hCat
  rw [hWord] at hCat
  have hDecode := actual_named_route_private_suffix_decodes_from_tag_and_word hw ban q hQ r hr s _ _ e p Z.path Z.route
  rw [hWord] at hDecode
  have hDec : W=decodePrivateRoute e c₀ w := hDecode
  obtain ⟨hLen,hStem,hNonpivot,hTime⟩ := deep_stem_actual_private_prices_are_one_injective_clock_chain hw ban
    e p q hQ r hr s x hX Z
  let atIndex (i : K) : Fin W.length := ⟨i.val.val,by rw [hLen]; exact i.val.isLt⟩
  have hAt (i : K) : W[(atIndex i).val].2=a i := by
    dsimp only [a,canonicalDeepPrivateAddress,atIndex]
    exact congrArg Prod.snd (List.getElem_of_eq hDec (atIndex i).isLt)
  have hL (i : K) : l < i.val.val ∧ i.val.val+1 < w.length :=
    (Finset.mem_filter.mp i.property).2
  have hAfter (i : K) : (atIndex i).val+1<W.length := by
    change i.val.val+1<W.length
    rw [hLen]
    exact (hL i).2
  have hNP (i : K) : a i≠p := by
    rw [←hAt]
    exact hNonpivot (atIndex i) (hAfter i)
  have hPinZero (i : K) : Z.sx (.inr (e,a i))=false :=
    hSelector _ (fun hh=>hNP i (congrArg Prod.snd (Sum.inr.inj hh)))
  have hRoom (i : K) : (a i).1.history.back.length<B := by
    have hPath := paired_pivot_path_length_le_depth _ _ _ q _ _ _ _ _ Z.route
    have hSub : W.length≤Z.path.length := List.length_filterMap_le ..
    have hj := (atIndex i).isLt
    have hDepth : (callStem W[(atIndex i).val].2.1).length=(atIndex i).val := (hStem (atIndex i)).2
    rw [hAt] at hDepth
    unfold callStem at hDepth
    rw [List.length_reverse] at hDepth
    exact hDepth.trans_lt (hj.trans_le (hSub.trans (hPath.trans hQ)))
  have hWidth (i : K) : (callStem (nextCall (a i))).length=i.val.val+1 := by
    rw [callStem_nextCall (a i).1 (a i) rfl (hRoom i),List.length_append,List.length_singleton]
    have hD : (callStem W[(atIndex i).val].2.1).length=i.val.val := (hStem (atIndex i)).2
    rw [hAt] at hD
    rw [hD]
  have hClock (i j : K) (hij : i.val.val<j.val.val) : x (pin j)<x (pin i) := by
    have h₀ := hTime (atIndex i) (atIndex j) hij (hAfter j)
    change masterScoreSelector x Z.sx (.inr (e,W[(atIndex j).val].2)) <
      masterScoreSelector x Z.sx (.inr (e,W[(atIndex i).val].2)) at h₀
    rw [hAt i,hAt j] at h₀
    simpa only [pin,masterScoreSelector,hPinZero] using h₀
  refine ⟨?_,?_,hClock⟩
  · intro i
    have ha : W[(atIndex i).val]∈decodePrivateRoute e c₀ w := by rw [←hDec]; exact List.getElem_mem _
    obtain ⟨hc,hSup⟩ := decoded_private_catalogue_words_have_supported_rows e c₀ hc₀ w hCat _ ha
    rw [hAt] at hc hSup
    have h := hPay (atIndex i) (hL i).1 (hAt i ▸ hNP i)
    dsimp only at h
    rw [hAt] at h
    obtain ⟨hA,hB,hC,hD,hE,hPassed⟩ := h
    refine ⟨hc,hSup,hWidth i,hA,hB,hC,hD,hE,?_⟩
    exact deep_full_leg_paid_row_uses_only_replica_zero ban e p (a i) q hD
      (hNP i) x Z.sx hSelector hPassed
  · intro i j h
    apply Subtype.ext
    apply Fin.ext
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hj|hj
    · exact (hClock i j hj).ne (congrArg x h).symm
    · exact (hClock j i hj).ne (congrArg x h)

end
end JSP960.TrueFourCycle
