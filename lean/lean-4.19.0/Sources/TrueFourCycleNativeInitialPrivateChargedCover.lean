module

public import TrueFourCycleNativeInitialPrivateCodeTransport
@[expose] public section

/-! The real private-pivot branch lies in the charged event
of its FIXED decoded code, not merely in an event with some
outcome-dependent portfolio data. Both decoder equivalences
preserve the actual resource tags and all marks on their
assigned lanes. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d k : ℕ}

set_option maxHeartbeats 12500000 in
theorem actual_private_pivot_in_its_charged_decoded_code
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ) (hx : Function.Injective x) (hUnit : ∀ p,x p∈Icc (0:ℝ) 1)
    (e : ExistingInitialLinkPort g v vs) (y : Address Unit g (trimOffers os ban) B)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (.inr (e.val,y)))
    (q : ℕ) (hDep : ∀ b,(leg b).depth≤q+1) (hCap : (leg true).depth+q≤B)
    (S : Finset (Fin L)) (dir : S→Bool) (o : S→Address Root g os B) (hKeep : (Finset.univ \ S).card≤2)
    (hO : ∀ j,Sum.inl (o j)∈(leg (dir j)).path ∧ (o j).2=τ j.val ∧
      (.inl (τ j.val) : EffectiveScopedBase g os B ban)≠.inr (e.val,y))
    (tag : S×Bool↪HostEdge g)
    (hTag : ∀ j,(nextCall (o j)).focus={tag (j,false),tag (j,true)})
    (hPhys : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val)
    (swaps : Bool×Bool) (fallback : HostEdge g)
    (word : ↥(existingInitialLinkWords (os:=os) ban B e.val k))
    (hWord : word.val=routedPrivateWord ban (leg true).path) :
    let code : EffectiveInitialMarkedCodes g os B ban v vs k :=
      (swaps,encodeActualNamedSeam v vs S dir tag hPhys,.inr ⟨e,word⟩)
    (∀ b,(leg b).sx=decodedInitialSelector ban v vs code num i b) →
    x∈chargedInitialDecodedEvent ban v vs τ fallback code num i q := by
  classical
  intro code hSel
  let C := code.2.1
  let N := DecodedInitialNamedSlots ban v vs code
  let K := DecodedInitialPrivateSlots ban v vs code
  let W := routedPrivateMembers ban (leg true).path
  let K₀ : Finset (Fin W.length) := Finset.univ.filter (fun j=>W[j].2≠y)
  let a (j : K₀) := W[j.val].2
  let ter := solePrivateTerminal ban e.val y
  let cl := initialFreshRows ban tag e.val a
  let p (j : S⊕K₀) : EffectiveScopedBase g os B ban :=
    Sum.elim (fun u : S=>.inl (τ u.val)) (fun u=>.inr (e.val,a u)) j
  let lane : S⊕K₀→Bool := Sum.elim dir (fun _=>true)
  let mark (j : S⊕K₀) := x (p j,(leg (lane j)).sx (p j))
  let src : (S×Bool)⊕K₀→S⊕K₀ := Sum.elim (fun z=>.inl z.1) Sum.inr
  let bank (j : (S×Bool)⊕K₀) (z : Address (HostEdge g) g (trimOffers os ban) B) :=
    x (taggedAttachmentScopeEmbedding ban (z,(leg (lane (src j))).sx (.inr (z.1.root,unitAddressOfTagged z))))
  let col := initialPaidChartColor (K:=↥K₀) dir
  let rk := initialPaidChartRank (L+B) (fun j : S=>routedNamedRank (dir j) j.val)
    (fun j : K₀=>(callStem (a j).1).length)
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T h=>hinit T (List.mem_toFinset.mp h)
  have hDep₀ : (leg true).depth≤B := by omega
  have hD := actual_initial_private_pivot_chart_membership hinit ban v vs hv τ hτ hBan x hx hUnit
    e.val y leg q hDep hCap S dir o hO tag hTag
  obtain ⟨_,hCap₀,hStem₀,hOne₀,hPi₀,hPterm₀,_,_,hRank₀,hPass₀⟩ := hD
  have hPD := fixed_initial_private_original_rows_and_order hinit ban v vs τ true x e.val y (leg true)
    q (hDep true) hCap
  obtain ⟨hDec,_,hPsep,hPinfo,_⟩ := hPD
  have hW : decodedInitialPrivatePath ban v vs code=W := by
    change decodePrivateRoute e.val (rootCall (L:=B) () {e.val}) word.val=W
    rw [hWord]
    exact hDec.symm
  have hLast : W.getLast?=some (e.val,y) :=
    routed_private_last_member_is_the_shared_mark ban e.val y (leg true).depth _ _ (leg true).cutoff
      _ (leg true).path (leg true).route
  have hST : IsPrivateStemChain e.val [] W := named_start_private_suffix_has_full_stem_chain hw ban
    (leg true).depth hDep₀ (leg true).root (leg true).focus (leg true).cutoff _ _ e.val y
    (leg true).path (leg true).route
  obtain ⟨Q,hPriv,hPrivLoss⟩ :=
    decoded_private_paid_fins_match_the_actual_branch ban v vs code e.val y W hW hLast hST
  have hEq : decodedInitialKept v vs C=S :=
    actual_initial_encoded_kept_eq v vs S dir tag hPhys
  let w (j : N) : S := ⟨j.val,Eq.mp
    (congrArg (fun t : Finset (Fin L)=>j.val∈t) hEq) j.property⟩
  have hWR : Function.Injective w := fun _ _ h=>Subtype.ext (congrArg (fun a : S=>a.val) h)
  have hWDir (j : N) : decodedInitialDirection v vs C j=dir (w j) :=
    (actual_initial_encoded_marks_recover_original_directions_and_tags v vs S dir tag hPhys (w j) j rfl).1
  have hWTag (j : N) (b : Bool) : decodedInitialTags v vs C (j,b)=tag (w j,b) :=
    (actual_initial_encoded_marks_recover_original_directions_and_tags v vs S dir tag hPhys (w j) j rfl).2 b
  let fM : DecodedInitialChartMarks ban v vs code→S⊕K₀ := Sum.elim (Sum.inl∘w) (Sum.inr∘Q)
  let fR : DecodedInitialChartRows ban v vs code→(S×Bool)⊕K₀ :=
    Sum.elim (fun j=>.inl (w j.1,j.2)) (Sum.inr∘Q)
  have hI : Function.Injective fM := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hWR (Sum.inl.inj h))
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (Q.injective (Sum.inr.inj h))
  have hR (j : DecodedInitialChartRows ban v vs code) : decodedInitialRow ban v vs code j=cl (fR j) := by
    cases j with
    | inl j =>
      change rootCall (L:=B) (decodedInitialTags v vs C j) {decodedInitialTags v vs C j}=
        rootCall (L:=B) (tag (w j.1,j.2)) {tag (w j.1,j.2)}
      obtain ⟨a,b⟩ := j
      rw [hWTag]
    | inr j =>
      change attachCallTag (decodedInitialPrivatePath ban v vs code)[j.val].1
        (nextCall (decodedInitialPrivatePath ban v vs code)[j.val].2)=
        attachCallTag e.val (nextCall (a (Q j)))
      rw [hPriv j]
  have hPin (j : DecodedInitialChartMarks ban v vs code) : decodedInitialMarkKey ban v vs τ code j=p (fM j) := by
    cases j with
    | inl j => rfl
    | inr j =>
      change (.inr (decodedInitialPrivatePath ban v vs code)[j.val] : EffectiveScopedBase g os B ban)=
        .inr (e.val,a (Q j))
      rw [hPriv j]
  have hTer : decodedInitialTerminal ban v vs code=ter := by
    simp [decodedInitialTerminal,hW,hLast,ter]
  have hSrc (j : DecodedInitialChartRows ban v vs code) : fM (decodedInitialSrc ban v vs code j)=src (fR j) := by
    cases j <;> rfl
  have hSel' (j : DecodedInitialChartMarks ban v vs code) :
      decodedInitialSelector ban v vs code num i (decodedInitialLane ban v vs code j)=
        (leg (lane (fM j))).sx := by
    cases j with
    | inl j =>
      change decodedInitialSelector ban v vs code num i (decodedInitialDirection v vs C j)=
        (leg (dir (w j))).sx
      rw [hWDir,←hSel]
    | inr j => exact (hSel true).symm
  have hCol (j : DecodedInitialChartMarks ban v vs code) : decodedInitialMarkDirection ban v vs code j=col (fM j) := by
    cases j with
    | inl j => exact congrArg Sum.inl (hWDir j)
    | inr j => rfl
  have hRk (j : DecodedInitialChartMarks ban v vs code) : decodedInitialMarkRank ban v vs code j=rk (fM j) := by
    cases j with
    | inl j =>
      change (L+B)-routedNamedRank (decodedInitialDirection v vs C j) j.val=(L+B)-routedNamedRank (dir (w j)) j.val
      rw [hWDir]
    | inr j =>
      change (L+B)-(callStem (decodedInitialPrivatePath ban v vs code)[j.val].2.1).length=
        (L+B)-(callStem (a (Q j)).1).length
      rw [hPriv j]
  have hNameLoss : (Finset.univ \ decodedInitialKept v vs code.2.1).card≤2 := by
    change (Finset.univ \ decodedInitialKept v vs C).card≤2
    rwa [hEq]
  have hK : (decodedInitialPrivatePath ban v vs code).length=k :=
    decoded_initial_private_length_on_its_word ban v vs code e word rfl
  obtain ⟨hBound,hLoss⟩ := decoded_paid_mark_count_from_named_private_losses ban v vs code hK hNameLoss hPrivLoss
  have hTagI : Function.Injective (decodedInitialTags v vs C) := by
    rintro ⟨j,b⟩ ⟨i,c⟩ h
    rw [hWTag,hWTag] at h
    have he := tag.injective h
    exact Prod.ext (hWR (congrArg Prod.fst he)) (congrArg (fun z : S×Bool=>z.2) he)
  have hRinj : Function.Injective (decodedInitialMarkKey ban v vs τ code) := by
    intro i j h
    apply hI
    apply hPi₀
    exact (hPin i).symm.trans (h.trans (hPin j))
  have hG : ValidDecodedInitialClockLayout ban v vs τ fallback code q := by
    refine ⟨hTagI,?_,?_,?_,?_,by omega,?_,hRinj,?_,hBound,hLoss⟩
    · intro j
      rw [hPriv j]
      exact ⟨(hPinfo (Q j)).1,(hPinfo (Q j)).2.1⟩
    · intro j
      rw [hPriv j]
      exact (hPinfo (Q j)).2.2.1
    · intro j
      rw [hPriv j,hTer]
      exact (hPinfo (Q j)).2.2.2.2.1
    · intro i j he
      change (callStem (nextCall (decodedInitialPrivatePath ban v vs code)[i.val].2)).length=
        (callStem (nextCall (decodedInitialPrivatePath ban v vs code)[j.val].2)).length at he
      rw [hPriv i,hPriv j] at he
      exact Q.injective (hPsep he)
    · intro j
      rw [hPriv j]
      exact (hPinfo (Q j)).2.2.2.1
    · intro j f a h
      rw [hTer]
      exact hPterm₀ (fM j) f a ((hPin j).symm.trans h)
  have hRankP : ∀ a b,col a=col b → mark a<mark b → rk a<rk b := by
    intro a b hc ht
    cases a <;> cases b <;> exact hRank₀ _ _ hc ht
  have hPassP (j : (S×Bool)⊕K₀) :
      privateRowPass (retainedSideCatalog {ter (cl j).root} (cl j)) q (mark (src j)) (bank j) := by
    cases j <;> exact hPass₀ _
  rw [chargedInitialDecodedEvent,ite_eq_left hG]
  let mark' (j : DecodedInitialChartMarks ban v vs code) := x (decodedInitialMarkKey ban v vs τ code j,
    decodedInitialSelector ban v vs code num i (decodedInitialLane ban v vs code j)
      (decodedInitialMarkKey ban v vs τ code j))
  have hM (j : DecodedInitialChartMarks ban v vs code) : mark' j=mark (fM j) := by
    simp only [mark',mark,hSel',hPin]
  change Function.Injective mark' ∧ (∀ j,mark' j∈Icc (0:ℝ) 1) ∧ _ ∧ _
  refine ⟨fun j k h=>hRinj (congrArg Prod.fst (hx h)),fun j=>hUnit _,?_,?_⟩
  · intro i j hc hM'
    rw [hCol,hCol] at hc
    change mark' i<mark' j at hM'
    rw [hM,hM] at hM'
    rw [hRk,hRk]
    exact hRankP (fM i) (fM j) hc hM'
  · intro j
    change privateRowPass (retainedSideCatalog
      ({decodedInitialTerminal ban v vs code (decodedInitialRow ban v vs code j).root} : Set _)
      (decodedInitialRow ban v vs code j)) q
      (mark' (decodedInitialSrc ban v vs code j))
      (fun a=>x (taggedAttachmentScopeEmbedding ban
        (a,decodedInitialSelector ban v vs code num i (decodedInitialLane ban v vs code
          (decodedInitialSrc ban v vs code j)) (.inr (a.1.root,unitAddressOfTagged a)))))
    rw [hR,hTer,hM,hSel',hSrc]
    exact hPassP (fR j)

end
end JSP960.TrueFourCycle

