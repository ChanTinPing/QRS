module

public import TrueFourCycleNativeLateActualNamedPortScopes
public import TrueFourCycleNativeInitialFreshGeometry
public import TrueFourCycleNativeUnifiedScopeEmbedding
@[expose] public section

/-! This is the actual bank to use on a fixed stopped chart:
full untouched named port scopes and a deep untouched exterior
entrance on the same tape. Distinct cones and pins are embedded
into the one complement of the old-record coordinate set. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {J K P Rep : Type*} [Fintype Rep]
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local instance : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

theorem private_key_outside_old_scope_if_reserved_entrance_prefix
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (named : Finset (OfferType os×Rep)) (u : Addr) (r : Rep)
    (v : List (OfferType (trimOffers os ban)))
    (hv : (u.1.root,v)∈late) (hP : v<+:word u) :
    taggedAttachmentScopeEmbedding ban (u,r)∉outsideSelectedNamedAndPrivateCones ban late named := by
  classical
  intro h
  have h₀ := (Finset.mem_sdiff.mp h).1
  change taggedAttachmentScopeEmbedding ban (u,r)∈Finset.univ.filter (fun q : ScopeKeys g os B ban Rep=>
    match q.1 with
    | .inl _ => True
    | .inr (e,a) => ∀ w,(e,w)∈late→¬w<+:addressGateWord a) at h₀
  have hU := (Finset.mem_filter.mp h₀).2
  exact hU v hv hP

set_option maxHeartbeats 5100000 in
theorem stopped_full_named_ports_and_deep_private_arm_build_one_unread_bank
    (tag : J→HostEdge g) (hTag : Function.Injective tag) (e : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hPos : ∀ k,0<(callStem (nextCall (a k))).length)
    (hDepth : Function.Injective (fun k=>(callStem (nextCall (a k))).length))
    (hTer : ∀ k,callStem (nextCall (a k))<+:ter e)
    (ports : Finset (HostEdge g)) (hPorts : ∀ j,tag j∈ports)
    (deep : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hDeep : ∀ k,∃ v,(e,v)∈deep ∧ v<+:callStem (nextCall (a k)))
    (named : Finset (OfferType os×Rep))
    (pin : P↪EffectiveScopedBase g os B ban) (rPin : P→Rep)
    (hNamed : ∀ p f,pin p=.inl f → (f,rPin p)∈named)
    (hPrivate : ∀ p f b,pin p=.inr (f,b) → addressGateWord b<+:ter f ∧
      ∃ v,(f,v)∈deep ∧ v<+:addressGateWord b)
    (rSide : ((J⊕K))→Addr→Rep) :
    let c := initialFreshRows ban tag e a
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    let I := Σ j : J⊕K,{u // u∈row j}
    let o (i : I) := i.2.val
    let read := outsideSelectedNamedAndPrivateCones ban
      (singletonEntranceScope ban ports∪deep) named
    ∃ key : P⊕(Σ i : I,{u // u∈Cone (o i)})↪{q // q∉read},
      (∀ p,(key (.inl p)).val=(pin p,rPin p)) ∧
      (∀ i (u : {u // u∈Cone (o i)}),(key (.inr ⟨i,u⟩)).val=
        taggedAttachmentScopeEmbedding ban (u.val,rSide i.1 u.val)) := by
  classical
  intro c row I o read
  have hD := initial_fresh_rows_tagged_geometry ban c ter (fun i : I=>i.1) o
    (fun i=>i.2.property) (by
      intro i j hi hj
      obtain ⟨p,u⟩ := i
      obtain ⟨q,v⟩ := j
      change p=q at hi
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext hj))
    (fun j=>by
      obtain ⟨w,hw,hW⟩ := initial_fresh_rows_have_terminal_prefixes ban tag e a ter hTer j
      exact (Set.mem_singleton_iff.mp hw) ▸ hW)
    (initial_fresh_rows_distinct_stems ban tag hTag e a hPos hDepth)
  have hA := initial_fresh_pins_avoid_tagged_cones ban c ter (fun i : I=>i.1) o (fun i=>i.2.property)
    pin (fun p f b h=>(hPrivate p f b h).1)
  have hPin (p : P) : (pin p,rPin p)∉read := by
    cases h : pin p with
    | inl f =>
      exact named_fresh_pin_outside_combined_old_scope ban _ named (f,rPin p) (hNamed p f h)
    | inr q =>
      obtain ⟨f,b⟩ := q
      obtain ⟨_,v,hv,hW⟩ := hPrivate p f b h
      have hh := private_key_outside_old_scope_if_reserved_entrance_prefix ban (singletonEntranceScope ban ports∪deep)
        named (attachAddressTag f b) (rPin p) v (Or.inr hv) hW
      change ((.inr (f,unitAddressOfTagged (attachAddressTag f b)),rPin p) : ScopeKeys g os B ban Rep)∉read at hh
      rw [tag_unitAddress_exact] at hh
      exact hh
  have hRows (i : I) (u : Addr) (hu : u∈Cone (o i)) :
      taggedAttachmentScopeEmbedding ban (u,rSide i.1 u)∉read := by
    have hC := (catalog_mem.mp (retainedSideCatalog_subset _ _ i.2.property)).1
    have hTag : u.1.root=(c i.1).root := hu.1.trans (congrArg Call.root hC)
    cases hI : i.1 with
    | inl j =>
      have hT : u.1.root=tag j := by simpa [c,hI,initialFreshRows,rootCall] using hTag
      let v := (word u).take 1
      apply private_key_outside_old_scope_if_reserved_entrance_prefix ban _ named u _ v
      · left
        refine ⟨hT.symm ▸ hPorts j,?_⟩
        change ((word u).take 1).length=1
        rw [List.length_take,min_eq_left]
        simp [word]
      · exact List.take_prefix _ _
    | inr j =>
      have hT : u.1.root=e := by simpa [c,hI,initialFreshRows,attachCallTag] using hTag
      obtain ⟨v,hv,hP⟩ := hDeep j
      have hO : v<+:word (o i) := by
        change v<+:callStem (o i).1++[(o i).2]
        rw [hC,hI]
        exact hP.trans (List.prefix_append _ _)
      exact private_key_outside_old_scope_if_reserved_entrance_prefix ban _ named u _ v
        (Or.inr (hT.symm ▸ hv)) (hO.trans hu.2)
  refine ⟨decodedUnreadBankEmbedding ban o hD pin rPin (fun i=>rSide i.1) hA read hPin hRows,
    ?_,?_⟩
  · intro p; rfl
  · intro i u; rfl

end
end JSP960.TrueFourCycle
