module

public import TrueFourCycleNativeInitialDecodedPaidCount
@[expose] public section

/-! A real named-pivot active pair is covered by its own
predeclared decoded code. The entire paid event is on one
fixed iid tape, not on a union of per-row positive conditions
or a resampling law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

set_option maxHeartbeats 6900000 in
theorem actual_named_pivot_in_its_charged_decoded_code
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ) (hx : Function.Injective x) (hUnit : ∀ p,x p∈Icc (0:ℝ) 1)
    (y : Fin L) (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (.inl (τ y)))
    (q : ℕ) (hDep : ∀ b,(leg b).depth≤q+1) (hCap : q≤B)
    (S : Finset (Fin L)) (dir : S→Bool) (o : S→Address Root g os B) (hKeep : (Finset.univ \ S).card≤2)
    (hO : ∀ j,Sum.inl (o j)∈(leg (dir j)).path ∧ (o j).2=τ j.val ∧ (τ j.val)≠τ y)
    (tag : S×Bool↪HostEdge g)
    (hTag : ∀ j,(nextCall (o j)).focus={tag (j,false),tag (j,true)})
    (hPhys : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val)
    (swaps : Bool×Bool) (fallback : HostEdge g) :
    let code : EffectiveInitialMarkedCodes g os B ban v vs 0 :=
      (swaps,encodeActualNamedSeam v vs S dir tag hPhys,.inl y)
    (∀ b,(leg b).sx=decodedInitialSelector ban v vs code num i b) →
    x∈chargedInitialDecodedEvent ban v vs τ fallback code num i q := by
  classical
  intro code hSel
  let C := code.2.1
  let N := DecodedInitialNamedSlots ban v vs code
  let K := DecodedInitialPrivateSlots ban v vs code
  have hEq : decodedInitialKept v vs C=S :=
    actual_initial_encoded_kept_eq v vs S dir tag hPhys
  let w (j : N) : S := ⟨j.val,by
    have h : j.val∈decodedInitialKept v vs C := j.property
    exact Eq.mp (congrArg (fun t : Finset (Fin L)=>j.val∈t) hEq) h⟩
  have hWR : Function.Injective w := fun _ _ h=>Subtype.ext (congrArg (fun a : S=>a.val) h)
  have hWDir (j : N) : decodedInitialDirection v vs C j=dir (w j) :=
    (actual_initial_encoded_marks_recover_original_directions_and_tags v vs S dir tag hPhys (w j) j rfl).1
  have hWTag (j : N) (b : Bool) : decodedInitialTags v vs C (j,b)=tag (w j,b) :=
    (actual_initial_encoded_marks_recover_original_directions_and_tags v vs S dir tag hPhys (w j) j rfl).2 b
  have hZero : (decodedInitialPrivatePath ban v vs code).length=0 := rfl
  have hEmpty (j : K) : False := by
    have h := j.val.isLt
    omega
  have hFall : decodedInitialTerminal ban v vs code=fun _=>[] := rfl
  have hTagI : Function.Injective (decodedInitialTags v vs C) := by
    rintro ⟨j,b⟩ ⟨i,c⟩ h
    rw [hWTag,hWTag] at h
    have he := tag.injective h
    exact Prod.ext (hWR (congrArg Prod.fst he)) (congrArg (fun z : S×Bool=>z.2) he)
  have hNameLoss : (Finset.univ \ decodedInitialKept v vs code.2.1).card≤2 := by
    change (Finset.univ \ decodedInitialKept v vs C).card≤2
    rwa [hEq]
  have hPrivLoss : (Finset.univ \ decodedInitialPrivateKept ban v vs code).card≤1 := by
    have hi := Finset.card_le_univ (Finset.univ \ decodedInitialPrivateKept ban v vs code)
    rw [Fintype.card_fin] at hi
    omega
  obtain ⟨hBound,hLoss⟩ := decoded_paid_mark_count_from_named_private_losses ban v vs code hZero hNameLoss hPrivLoss
  have hPin : Function.Injective (decodedInitialMarkKey ban v vs τ code) := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (named_cone_offers_distinct v vs hv τ hτ (Sum.inl.inj h)))
      | inr b => exact (hEmpty b).elim
    | inr a => exact (hEmpty a).elim
  have hG : ValidDecodedInitialClockLayout ban v vs τ fallback code q := by
    refine ⟨hTagI,(fun j=>(hEmpty j).elim),(fun j=>(hEmpty j).elim),(fun j=>(hEmpty j).elim),
      (fun i _ _=>(hEmpty i).elim),hCap,(fun j=>(hEmpty j).elim),hPin,?_,hBound,hLoss⟩
    rintro (j|j) a b h
    · cases h
    · exact (hEmpty j).elim
  have hData := actual_initial_named_pivot_chart_membership hinit ban v vs hv τ hτ hBan x hx hUnit
    (τ y) leg q hDep hCap S dir o hO tag hTag
  rw [chargedInitialDecodedEvent,ite_eq_left hG]
  let pin := decodedInitialMarkKey ban v vs τ code
  let f (j : DecodedInitialChartMarks ban v vs code) :=
    decodedInitialSelector ban v vs code num i (decodedInitialLane ban v vs code j)
  let mark (j : DecodedInitialChartMarks ban v vs code) := x (pin j,f j (pin j))
  have hMark (j : N) : mark (.inl j)=
      x (.inl (τ (w j).val),(leg (dir (w j))).sx (.inl (τ (w j).val))) := by
    change x (.inl (τ j.val),decodedInitialSelector ban v vs code num i
      (decodedInitialDirection v vs C j) (.inl (τ j.val)))=_
    rw [hWDir,←hSel]
  change Function.Injective mark ∧ (∀ j,mark j∈Icc (0:ℝ) 1) ∧ _ ∧ _
  refine ⟨fun j k h=>hPin (congrArg Prod.fst (hx h)),fun _=>hUnit _,?_,?_⟩
  · rintro (a|a) (b|b) hc ht
    · have hColor : decodedInitialDirection v vs C a=decodedInitialDirection v vs C b := Sum.inl.inj hc
      rw [hWDir a,hWDir b] at hColor
      change mark (.inl a)<mark (.inl b) at ht
      rw [hMark a,hMark b] at ht
      have hr := hData.2.2.2.2.2.2.1 (w a) (w b) hColor ht
      change (L+B)-routedNamedRank (decodedInitialDirection v vs C a) a.val <
        (L+B)-routedNamedRank (decodedInitialDirection v vs C b) b.val
      rw [hWDir a,hWDir b]
      change L-routedNamedRank (dir (w a)) a.val < L-routedNamedRank (dir (w b)) b.val at hr
      omega
    · exact (hEmpty b).elim
    · exact (hEmpty a).elim
    · exact (hEmpty a).elim
  · rintro (⟨j,b⟩|j)
    · have ht := hData.2.2.2.2.2.2.2 (w j,b)
      change privateRowPass (retainedSideCatalog
        ({decodedInitialTerminal ban v vs code (decodedInitialTags v vs C (j,b))} : Set _)
        (rootCall (L:=B) (decodedInitialTags v vs C (j,b)) {decodedInitialTags v vs C (j,b)})) q
          (mark (.inl j))
          (fun a=>x (taggedAttachmentScopeEmbedding ban (a,
            decodedInitialSelector ban v vs code num i (decodedInitialDirection v vs C j)
              (.inr (a.1.root,unitAddressOfTagged a)))))
      rw [hFall,hWTag,hMark,hWDir,←hSel]
      exact ht
    · exact (hEmpty j).elim

end
end JSP960.TrueFourCycle

