module

public import TrueFourCycleNativeInitialLegPrivateAdmission
@[expose] public section

/-! Assemble the actual private-pivot witness into ONE ordered
chart on the original scoped master tape. The paid named sites
have already been picked from the two legal legs (by the seam
constructor). Their two tags and the private child callers are
not free choices. This statement supplies the deterministic
chart-membership side of the initial diagnostic cover. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 8100000 in
theorem actual_initial_private_pivot_chart_membership
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Rep→ℝ) (hx : Function.Injective x) (hUnit : ∀ p,x p∈Icc (0:ℝ) 1)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (.inr (e,y)))
    (q : ℕ) (hDep : ∀ b,(leg b).depth≤q+1) (hCap : (leg true).depth+q≤B)
    (S : Finset (Fin L)) (dir : S→Bool) (o : S→Address Root g os B)
    (hO : ∀ j,Sum.inl (o j)∈(leg (dir j)).path ∧ (o j).2=τ j.val ∧
      (.inl (τ j.val) : EffectiveScopedBase g os B ban)≠.inr (e,y))
    (tag : S×Bool↪HostEdge g)
    (hTag : ∀ j,(nextCall (o j)).focus={tag (j,false),tag (j,true)}) :
    let Z := leg true
    let W := routedPrivateMembers ban Z.path
    let K : Finset (Fin W.length) := Finset.univ.filter (fun i=>W[i].2≠y)
    let a (j : K) := W[j.val].2
    let ter := solePrivateTerminal ban e y
    let cl := initialFreshRows ban (fun z : S×Bool=>tag z) e a
    let r (j : S⊕K) : EffectiveScopedBase g os B ban :=
      Sum.elim (fun i : S=>.inl (τ i.val)) (fun j=>.inr (e,a j)) j
    let rPin (j : S⊕K) : Rep :=
      Sum.elim (fun i : S=>(leg (dir i)).sx (r (.inl i))) (fun j=>Z.sx (r (.inr j))) j
    let rSide (j : (S×Bool)⊕K) (a : Address (HostEdge g) g (trimOffers os ban) B) : Rep :=
      Sum.elim (fun i : S×Bool=>(leg (dir i.1)).sx (.inr (a.1.root,unitAddressOfTagged a)))
        (fun _ : K=>Z.sx (.inr (a.1.root,unitAddressOfTagged a))) j
    let src (j : (S×Bool)⊕K) : S⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr j
    let mark (j : S⊕K) := x (r j,rPin j)
    let bank (j : (S×Bool)⊕K) (a : Address (HostEdge g) g (trimOffers os ban) B) :=
      x (taggedAttachmentScopeEmbedding ban (a,rSide j a))
    let color := initialPaidChartColor (K:=K) dir
    let rank := initialPaidChartRank (L+B) (fun j : S=>routedNamedRank (dir j) j.val)
      (fun j : K=>(callStem (a j).1).length)
    (Finset.univ \ K).card=1 ∧
    (∀ j,(cl j).history.back.length+q≤B) ∧
    (∀ j,callStem (cl j)<+:ter (cl j).root) ∧
    (∀ i j,(cl i).root=(cl j).root → callStem (cl i)=callStem (cl j) → i=j) ∧
    Function.Injective r ∧
    (∀ p f b,r p=.inr (f,b) → addressGateWord b<+:ter f) ∧
    Function.Injective mark ∧ (∀ j,mark j∈Icc (0:ℝ) 1) ∧
    (∀ i j,color i=color j → mark i<mark j → rank i<rank j) ∧
    ∀ j,privateRowPass (retainedSideCatalog {ter (cl j).root} (cl j)) q
      (mark (src j)) (bank j) := by
  classical
  intro Z W K a ter cl r rPin rSide src mark bank color rank
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hz : Z.depth≤B := by have h := hCap; change Z.depth+q≤B at h; omega
  have hqb : q≤B := by have h := hCap; omega
  have hT : ter e=addressGateWord y := by simp [ter,solePrivateTerminal]
  have hD := fixed_initial_private_original_rows_and_order hinit ban v vs τ true x e y Z q (hDep true) hCap
  obtain ⟨_,hSkip,hSep,hPrivate,hPrivateOrder⟩ := hD
  have hNamed := fixed_initial_named_original_rows_and_order hinit ban v vs hv τ hτ hBan
    x (.inr (e,y)) leg q hDep hqb ter (sole_private_terminal_reserves_mark ban e y) S dir o hO tag hTag
  have hStems : IsPrivateStemChain e [] W :=
    named_start_private_suffix_has_full_stem_chain hw ban Z.depth hz Z.root Z.focus Z.cutoff
      _ _ e y Z.path Z.route
  have hWord : W.map (fun p=>p.2.2)=addressGateWord y :=
    (private_members_map_gate_is_routed_word ban Z.path).trans
      (routed_private_pivot_word_is_unique_from_any_named_start hw ban Z.depth hz
        Z.root Z.focus Z.cutoff _ _ e y Z.path Z.route)
  have hNames : Function.Injective τ := fun _ _ h=>named_cone_offers_distinct v vs hv τ hτ h
  have hAllPins := actual_whole_link_and_private_word_pins_are_distinct ban τ hNames e W hStems
  let sub : S⊕K→Fin L⊕Fin W.length :=
    Sum.elim (fun i=>.inl i.val) (fun j=>.inr j.val)
  have hSub : Function.Injective sub := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  have hR : r=routedWholeLinkPrivatePins ban τ e W∘sub := by
    funext i
    cases i <;> rfl
  have hInj : Function.Injective r := hR.symm ▸ hAllPins.comp hSub
  have hTStem (j : K) : callStem (nextCall (a j))<+:ter e := (hPrivate j).2.2.2.2.1
  have hGPos (j : K) : 0<(callStem (nextCall (a j))).length := (hPrivate j).2.2.1
  refine ⟨hSkip,?_,?_,?_,hInj,?_,?_,fun j=>hUnit _,?_,?_⟩
  · intro j
    cases j with
    | inl j => simpa [cl,initialFreshRows,rootCall,History.empty] using hqb
    | inr j => exact (hPrivate j).2.2.2.1
  · intro j
    cases j with
    | inl j => exact List.nil_prefix
    | inr j => exact hTStem j
  · exact initial_fresh_rows_distinct_stems ban tag tag.injective e a hGPos hSep
  · intro p f b hp
    apply actual_whole_link_and_private_word_pins_covered ban τ e W hStems ter (hT.trans hWord.symm)
      (sub p) f b
    exact (congrFun hR p).symm.trans hp
  · intro i j h
    exact hInj (congrArg Prod.fst (hx h))
  · have hSum : Sum.elim (fun i : S=>mark (.inl i)) (fun i : K=>mark (.inr i))=mark := by
      funext j
      cases j <;> rfl
    rw [←hSum]
    apply initial_chart_rank_from_three_actual_routes dir (L+B)
      (fun j : S=>routedNamedRank (dir j) j.val) (fun j : K=>(callStem (a j).1).length)
      (fun i : S=>mark (.inl i)) (fun i : K=>mark (.inr i))
    · intro j
      unfold routedNamedRank
      split <;> omega
    · intro j
      have hLen := (private_stem_chain_terminal_prefix e [] W hStems (W[j.val])
        (List.getElem_mem j.val.isLt)).length_le
      have hWordDepth : (addressGateWord y).length≤Z.depth := by
        rw [←routed_private_pivot_word_is_unique_from_any_named_start hw ban Z.depth hz Z.root Z.focus
          Z.cutoff _ _ e y Z.path Z.route]
        exact (length_routedPrivateWord_le_path ban Z.path).trans
          (paired_pivot_path_length_le_depth _ _ _ Z.depth _ _ _ _ _ Z.route)
      rw [List.nil_append,hWord] at hLen
      change (addressGateWord (a j)).length≤_ at hLen
      simp only [addressGateWord,List.length_append,List.length_singleton] at hLen hWordDepth
      omega
    · intro i j hc ht
      rw [←hc]
      exact hNamed.2 i j hc ht
    · exact hPrivateOrder
  · intro j
    cases j with
    | inl j => exact hNamed.1 j.1 j.2
    | inr j => exact (hPrivate j).2.2.2.2.2

end
end JSP960.TrueFourCycle

