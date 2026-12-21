module

public import TrueFourCycleNativeLateLongNamedFixedPlan
public import TrueFourCycleNativeLateLongOldPhysicalDecoder
public import TrueFourCycleNativeLateActualDeepProgram
@[expose] public section

/-! Pair the named positive rows and the private continuation
with the exact deterministic fresh coordinate map needed by the
chamber. Its one selector for private rows is the original full
lane, not averaged over the two legs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 8500000 in
theorem actual_long_fresh_mixed_rows_admit_one_decoded_bank
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (fresh : Finset (Fin L)) (dir : fresh→Bool)
    (live : ∀ j : fresh,coneIncomingCharge v vs (dir j) j.val⊆g.toFinset)
    (ban : Finset Offer) (q : ℕ) (x : ScopeKeys g os B ban Bool→ℝ)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (select : Bool→EffectiveScopedBase g os B ban→Bool) :
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let ter := solePrivateTerminal ban e p
    let tag (z : fresh×Bool) := canonicalConePaidTag v vs (dir z.1) z.1.val (live z.1) z.2
    let mark (j : fresh) : ScopeKeys g os B ban Bool := (.inl (τ j.val),select (dir j) (.inl (τ j.val)))
    let markP (i : K) : ScopeKeys g os B ban Bool := (.inr (e,a i),false)
    let site := Sum.elim mark markP
    let c := initialFreshRows ban tag e a
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    let src : (fresh×Bool)⊕K→fresh⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    let rSide : ((fresh×Bool)⊕K)→Address (HostEdge g) g (trimOffers os ban) B→Bool :=
      Sum.elim (fun z o=>select (dir z.1) (.inr (o.1.root,unitAddressOfTagged o))) (fun _ _=>false)
    (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
      callStem (nextCall (a i))<+:w ∧ w.take (l+1)<+:addressGateWord (a i) ∧
      w.take (l+1)<+:callStem (nextCall (a i)) ∧
      (e,w.take (l+1))∈latePrivateEntrance e p l ∧ addressGateWord (a i)<+:w) →
    (∀ j b,privateRowPass (retainedSideCatalog {ter (tag (j,b))} (rootCall (L:=B) (tag (j,b)) {tag (j,b)}))
      q (x (mark j)) (fun o=>x (taggedAttachmentScopeEmbedding ban
        (o,select (dir j) (.inr (o.1.root,unitAddressOfTagged o)))))) →
    (∀ j : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a j))))
      q (x (markP j)) (fun o=>x (taggedAttachmentScopeEmbedding ban (o,false)))) →
    ∃ fpin : fresh⊕K↪EffectiveScopedBase g os B ban,
      let rPin := Prod.snd∘site
      let named := @Finset.image _ _ (Classical.decEq _)
        (fun j : fresh=>(τ j.val,select (dir j) (.inl (τ j.val)))) Finset.univ
      let deep := latePrivateEntrance e p l
      (∀ j,(fpin j,rPin j)=site j) ∧
      Function.Injective site ∧
      (∀ j f,fpin j=.inl f→(f,rPin j)∈named) ∧
      (∀ j f b,fpin j=.inr (f,b)→addressGateWord b<+:ter f ∧
        ∃ z,(f,z)∈deep ∧ z<+:addressGateWord b) ∧
      (∀ k : K,∃ z,(e,z)∈deep ∧ z<+:callStem (nextCall (a k))) ∧
      (∀ k : K,0<(callStem (nextCall (a k))).length) ∧
      Function.Injective (fun k : K=>(callStem (nextCall (a k))).length) ∧
      (∀ k : K,callStem (nextCall (a k))<+:ter e) ∧
      (∀ i,privateRowPass (row i) q (x (site (src i)))
        (fun u=>x (taggedAttachmentScopeEmbedding ban (u,rSide i u)))) := by
  classical
  intro w K a ter tag mark markP site c row src rSide hShape hNamedRows hPrivateRows
  have hDepth : Function.Injective (fun k : K=>(callStem (nextCall (a k))).length) := by
    intro j k he
    change (callStem (nextCall (a j))).length=(callStem (nextCall (a k))).length at he
    rw [(hShape j).1,(hShape k).1] at he
    exact Subtype.ext (Fin.ext (Nat.add_right_cancel he))
  have ha : Function.Injective a :=
    fun _ _ h=>hDepth (congrArg (fun o=>(callStem (nextCall o)).length) h)
  have hTag : Function.Injective (fun j : fresh=>τ j.val) :=
    fun _ _ h=>Subtype.ext (named_cone_offers_distinct v vs hv τ hτ h)
  let τ' : fresh↪OfferType os := ⟨fun j=>τ j.val,hTag⟩
  let a' : K↪Address Unit g (trimOffers os ban) B := ⟨a,ha⟩
  let fpin := namedAndOrdinaryFreshKeys ban τ' e a'
  have hSite (j : fresh⊕K) : (fpin j,(Prod.snd∘site) j)=site j := by cases j <;> rfl
  have hTer : ter e=w := by simp [ter,solePrivateTerminal,w]
  obtain ⟨_,hP⟩ := actual_named_and_ordinary_fresh_key_geometry ban τ' e a' (Prod.snd∘site) ter
    (latePrivateEntrance e p l) (by
      intro j
      rw [hTer]
      exact ⟨(hShape j).2.2.2.2.2,
        w.take (l+1),(hShape j).2.2.2.2.1,(hShape j).2.2.1⟩)
  refine ⟨fpin,hSite,?_,?_,hP,?_,?_,hDepth,?_,?_⟩
  · intro j k h
    exact fpin.injective (congrArg Prod.fst ((hSite j).trans (h.trans (hSite k).symm)))
  · rintro (i|i) f h
    · have he : τ i.val=f := Sum.inl.inj h
      letI : DecidableEq (OfferType os × Bool) := Classical.decEq _
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (fun z=>(z,select (dir i) (.inl (τ i.val)))) he⟩
    · cases h
  · intro j
    exact ⟨w.take (l+1),(hShape j).2.2.2.2.1,(hShape j).2.2.2.1⟩
  · intro j
    rw [(hShape j).1]
    omega
  · intro j
    rw [hTer]
    exact (hShape j).2.1
  · rintro (j|j)
    · exact hNamedRows j.1 j.2
    · change privateRowPass (retainedSideCatalog {ter e} (attachCallTag e (nextCall (a j))))
        q (x (markP j)) (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))
      rw [hTer]
      exact hPrivateRows j

end
end JSP960.TrueFourCycle

