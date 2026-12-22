module

public import TrueFourCycleNativeRoutedCoreBits
public import TrueFourCycleNativeCoreResourceLifetime
@[expose] public section

/-! Exact recursion of a routed core call into independent-address
outside banks and named children. The outside observations at a given
port use the same singleton trimmed root even on different core visits.
This is a pathwise statement before clock product and depth estimates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def routedOutsideBit (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (k : ℕ) (e : HostEdge g) (t : ℝ) : Bool :=
  (timed (fun a=>get (.inr (e,a))) catalog nextCall k (outsideSingleCall ban B e) t).2

theorem routed_core_offered_at_port_exact
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (hParent : ∀ U, c.parent=some U → U.val∈ban)
    (e : HostEdge g) (he : e∈c.focus) (T : OfferType os) (hOff : T.val∉ban)
    (hT : e.val∈faceEdges T.val) :
    (c,T)∈catalog c ∧
    realRoutedCoreAddress ban (c,T)=.inr (e,effectiveEntryAddress ban e T hOff) := by
  classical
  have hPar : some T.val≠(physicalCall c).parent := by
    intro heq
    cases hp:c.parent with
    | none => simp [physicalCall,hp] at heq
    | some U =>
      have hv : T.val=U.val := by
        change some T.val=c.parent.map (fun z : OfferType os=>z.val) at heq
        rw [hp] at heq
        exact Option.some.inj heq
      exact hOff (hv.symm ▸ hParent U hp)
  have hc : (c,T)∈catalog c := catalog_mem.mpr
    ⟨rfl,hPar,e.val,(physicalFocus_mem_iff c e).mpr he,mem_faceEdges.mp hT⟩
  obtain ⟨f,hf,_,hF,hUniq⟩ := effective_first_owner_is_the_true_focus
    (fun U hU=>hinit U (List.mem_toFinset.mp hU)) c hSup T hc
  have ef : e=f := hUniq e he hT
  exact ⟨hc,by rw [realRoutedCoreAddress,dite_eq_left hOff,hF,ef]⟩

set_option maxHeartbeats 8300000 in
theorem routed_core_bit_eq_named_and_outside_children
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (get : EffectiveScopedBase g os B ban→ℝ) (c : Call Root g os B)
    (hSup : supportedFocus c)
    (hParent : ∀ U,c.parent=some U→U.val∈ban)
    (k : ℕ) (t : ℝ) :
    let key := realRoutedEffectiveKey (Root:=Root) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (timed (get∘key) cat nxt (k+1) (.inl c) t).2=true ↔
      (∀ e∈c.focus,routedOutsideBit ban get (k+1) e t=true) ∧
      (∀ T : OfferType os,(c,T)∈catalog c → T.val∈ban → get (.inl T)<t →
        (timed (get∘key) cat nxt k (.inl (nextCall (c,T))) (get (.inl T))).2=false) := by
  classical
  intro key cat nxt
  rw [timed_succ_bit_iff_all_earlier_reject]
  have hTagged (e : HostEdge g) (U : Address Unit g (trimOffers os ban) B) :
      (timed (get∘key) cat nxt k (.inr (e,nextCall U)) (get (.inr (e,U)))).2 =
        (timed (fun a=>get (.inr (e,a))) catalog nextCall k (nextCall U) (get (.inr (e,U)))).2 :=
    routed_effective_private_branch_reads_the_tagged_tape (Root:=Root) _ _ _ _ _ _
  constructor
  · intro h
    constructor
    · intro e he
      unfold routedOutsideBit
      rw [timed_succ_bit_iff_all_earlier_reject]
      intro U hU ht
      obtain ⟨hc,hT⟩ := catalog_mem.mp hU
      let T := thinType ban U.2
      have hO : T.val∉ban := ((mem_trim_iff os ban T.val).mp (List.mem_toFinset.mp U.2.property)).2
      have hE : e.val∈faceEdges T.val := by
        obtain ⟨_,a,ha,hA⟩ := hT
        rw [outside_single_focus,Finset.mem_singleton] at ha
        exact mem_faceEdges.mpr (ha ▸ hA)
      obtain ⟨hCat,hM⟩ := routed_core_offered_at_port_exact hinit ban c hSup hParent e he T hO hE
      have hAddr : effectiveEntryAddress (B:=B) ban e T hO=U := by
        apply Prod.ext
        · exact hc.symm
        · exact Subtype.ext rfl
      have hRt : .inr (e,U)∈cat (.inl c) := by
        change .inr (e,U)∈(catalog c).map (realRoutedCoreAddress ban)
        exact List.mem_map.mpr ⟨(c,T),hCat,hM.trans (congrArg (fun z=>Sum.inr (e,z)) hAddr)⟩
      have hB := h _ hRt ht
      change (timed (get∘key) cat nxt k (.inr (e,nextCall U)) (get (.inr (e,U)))).2=false at hB
      exact (hTagged e U).symm.trans hB
    · intro T hT hb ht
      have hm : realRoutedCoreAddress ban (c,T)=.inl (c,T) := by
        simp [realRoutedCoreAddress,hb]
      have hIn : .inl (c,T)∈cat (.inl c) :=
        List.mem_map.mpr ⟨(c,T),hT,hm⟩
      exact h _ hIn ht
  · rintro ⟨hOut,hNamed⟩ u hu ht
    obtain ⟨⟨a,T⟩,ho,rfl⟩ := List.mem_map.mp hu
    have ha : a=c := (catalog_mem.mp ho).1
    subst a
    by_cases hb : T.val∈ban
    · have hm : realRoutedCoreAddress ban (c,T)=.inl (c,T) := by
        simp [realRoutedCoreAddress,hb]
      rw [hm] at ht ⊢
      exact hNamed T ho hb ht
    · obtain ⟨e,he,hT,hOwner,_⟩ := effective_first_owner_is_the_true_focus
        (fun U hU=>hinit U (List.mem_toFinset.mp hU)) c hSup T ho
      let U := effectiveEntryAddress (B:=B) ban e T hb
      have hm : realRoutedCoreAddress ban (c,T)=.inr (e,U) := by
        simp [realRoutedCoreAddress,hb,hOwner,U]
      have hU : U∈catalog (outsideSingleCall ban B e) := by
        apply catalog_mem.mpr
        refine ⟨rfl,?_⟩
        simp [candidate,U,effectiveEntryAddress,outside_single_focus,outside_single_parent]
        change e.val∈T.val.edges
        exact mem_faceEdges.mp hT
      rw [hm] at ht ⊢
      have heq := hOut e he
      unfold routedOutsideBit at heq
      rw [timed_succ_bit_iff_all_earlier_reject] at heq
      exact (hTagged e U).trans (heq U hU ht)

end
end JSP960.TrueFourCycle
