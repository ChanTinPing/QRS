module

public import TrueFourCycleNativeLateActualMixedChamber
public import TrueFourCycleNativeLateFixedDeepLayout
public import TrueFourCycleNativeLateOriginalMeasure
public import TrueFourCycleNativeLateFixedOldProgram
@[expose] public section

/-! One fixed ordinary exterior chart chamber: exact old read
certificate and untouched deep row assays imply its simultaneous
unconditional clock payment. Named ports are not charged here,
so this version is intended for a bounded (tetrahedral) core. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookSingleSurvival.CompetitionConditioning
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root A : Type*} {g : Graph} {os : List Offer} {B m : ℕ}
variable [Fintype Root] [Fintype A]
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 14000000 in
theorem fixed_ordinary_exterior_chamber_payment
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool))
    (hB : 0<B) (hQ : q≤B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (core : Finset Edge) (enlarged : Finset ℕ) (roots : Set (Call Root g os B))
    (hEnlarged : within enlarged g.toFinset=core)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆core)
    (oldBan : Finset Offer) (hOldBan : ∀ T∈os,T∈oldBan↔faceEdges T⊆core)
    (hInternal : ∀ T∈oldBan,faceEdges T⊆core)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (ord : A⊕(↑(deepPrivateSlots l (addressGateWord p).length)) ≃ Fin m)
    (pin : A→ScopeKeys g os B ban Bool)
    (oldKey : A↪RealKeys os Bool) (hKey : ∀ j,scopedReplayClockPhysical ban (pin j)=oldKey j)
    (hGone : ∀ j,(oldKey j).1.val∈oldBan)
    (dummy : freeIndices oldKey) (pick : A→Offer→Bool)
    (addr : A→Address Root g os B→ScopeKeys g os B ban Bool)
    (hAddr : ∀ j a,scopedReplayClockPhysical ban (addr j a)=(a.2,pick j a.2.val))
    (d : A→Call Unit g (trimOffers os oldBan) B) (k : A→ℕ)
    (κ : ℝ) (hκ : 1024≤κ)
    (hPrice : ∀ j,∀ t∈Icc (0:ℝ) 1,callMass (d j) (k j+1) t≤(4:ℝ≥0∞)*weightENN κ t)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s) :
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let O := ScopeKeys g os B ban Bool
    let read := outsideSelectedPrivateCones (Rep:=Bool) ban (latePrivateEntrance e p l)
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let P := actualPresentation Root g os B hinit
    let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []).readProgram
    let check := oldAssayExistCheck catalog nextCall (fun j=>k j+1) addr pin
      (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots oldBan d k z.1)
      (fun (z : Ans) _=>z.1)
    let pF (i : K) : O := (.inr (e,a i),false)
    let clocks (x : O→ℝ) := (x∘Sum.elim pin pF)∘ord.symm
    (∀ j,pin j∈read) →
    (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
      (nextCall (a i)).history.back.length+q≤B) →
    (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
      callStem (nextCall (a i))<+:w ∧ (w.take (l+1))<+:addressGateWord (a i) ∧
      (w.take (l+1))<+:callStem (nextCall (a i)) ∧
      (e,w.take (l+1))∈latePrivateEntrance e p l ∧ addressGateWord (a i)<+:w) →
    ∀ event : Set (O→ℝ),
    (∀ x∈event,
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>(∀ j,pin j∈z.1) ∧ z.2.2=true) ∧
      StrictMono (clocks x) ∧ (∀ j,clocks x j∈Icc (0:ℝ) 1) ∧
      ∀ i : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a i)))) q
        (x (pF i)) (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))) →
    (PriorityClockLaw.clockMeasure clockMeasure) event ≤
      ((4:ℝ≥0∞)^Fintype.card A*(16:ℝ≥0∞)^Fintype.card K)*
        ((ENNReal.ofReal (paidWindowMass κ 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro w K a O read Ans P G check pF clocks hPin hCats hShape event hEvent
  let old := oldSlotsOfOrder ord
  let eA := (oldPaymentEquiv ord).symm
  let eK := (freshPaymentEquiv ord).symm
  let slot := (Equiv.emptySum Empty K).trans (freshPaymentEquiv ord)
  let tag (z : Empty×Bool) : HostEdge g := z.1.elim
  let c := initialFreshRows ban tag e a
  let row := fun j=>retainedSideCatalog {w} (c j)
  let I := Σ j : (Empty×Bool)⊕K,{u // u∈row j}
  let P₁ := {j : Fin m // j∉old}
  let ν := PriorityClockLaw.clockMeasure (I:=O) clockMeasure
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
  let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
  let X₀ := {o : O // o∈read}→ℝ
  let X₁ := {o : O // o∉read}→ℝ
  let oldPin : X₀ → (↑old) → ℝ := fun x j=>x ⟨pin (eA j),hPin (eA j)⟩
  let keyA : old↪RealKeys os Bool := eA.toEmbedding.trans oldKey
  let dummyA : freeIndices keyA := ⟨dummy.val,fun h=>by
    obtain ⟨j,hj⟩ := h
    exact dummy.property ⟨eA j,hj⟩⟩
  have hCap (J) (hJ : J∈Js) : q+J.root.history.back.length≤B := by
    rw [(hWord J hJ).1,List.length_nil,Nat.add_zero]
    exact hQ
  obtain ⟨key,hF,hA⟩ := fixed_deep_word_fresh_bank ban e p l ord hShape
  let fresh (z : X₀×X₁) (j : P₁) := z.2 (key (.inl j))
  let src : (Empty×Bool)⊕K→Empty⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
  let pay := {z : X₀×X₁ | (StrictMono (S.symm (oldPin z.1,fresh z)) ∧
    (∀ j,S.symm (oldPin z.1,fresh z) j∈Icc (0:ℝ) 1)) ∧
    ∀ i : I,(fun u : {z // z∈Cone i.2.val}=>z.2 (key (.inr ⟨i,u⟩)))∈
      freshCandidateConeMass i.2.val q (fresh z (slot (src i.1)))}
  let checkA := oldAssayExistCheck catalog nextCall (fun j=>k (eA j)+1) (addr∘eA) (pin∘eA)
    (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots oldBan (d∘eA) (k∘eA) z.1)
    (fun (z : Ans) _=>z.1)
  let C := stoppedScopeCell (recordCheckedProgram checkA [] G) read
    (fun z=>(True ∧ (∀ j,(pin∘eA) j∈z.1)) ∧ z.2.2=true)
  have hBound := actual_decoded_old_and_new_chronological_chamber_mass
    (J:=Empty) (K:=K) hinit seed seen ban q Js hB hRoot hWord hCap hCanon hAll hBan
    core enlarged roots hEnlarged hRoots oldBan hOldBan hInternal read (fun _=>True)
    old (pin∘eA) (fun j=>hPin (eA j)) keyA (fun j=>hKey (eA j))
    (fun j=>hGone (eA j)) dummyA (pick∘eA) (addr∘eA) (fun j z=>hAddr (eA j) z)
    (d∘eA) (k∘eA) κ hκ 4 (fun j=>hPrice (eA j)) slot hw tag e a
    (fun j=>⟨(hCats j).1,(hCats j).2.1⟩) (fun _=>w) q hQ (fun j=>(hCats j).2.2)
    hC hS key
  have hBound' : Measure.map split (ν.restrict C) pay≤_ := hBound
  rw [oldSlotsOfOrder_card ord, Fintype.card_sum,Fintype.card_empty,zero_add] at hBound'
  apply le_trans ?_ hBound'
  have hMeas : MeasurableSet pay :=
    measurable_paid_chamber_of_bank read old (fun i : I=>i.2.val) (fun _=>q) oldPin
      (Measurable.of_eval (fun _=>measurable_pi_apply _)) key (fun i=>slot (src i.1)) id
  apply event_le_restricted_split_measure ν split event C pay hMeas
  intro x hx
  obtain ⟨hOld,hTime,hUnit,hRows⟩ := hEvent x hx
  have hPA (j : P₁) : (key (.inl j)).val=pF (eK j) := by
    simpa [slot,eK] using hF (eK j)
  have hTime' : S.symm (oldPin (split x).1,x∘(pF∘eK))=clocks x := by
    funext j
    by_cases hj : j∈old
    · change (if hj : j∈old then x (pin (eA ⟨j,hj⟩)) else x (pF (eK ⟨j,hj⟩)))=_
      rw [dite_eq_left hj]
      obtain ⟨j',hj'⟩ := (mem_old_slots_iff ord j).mp hj
      have he : eA ⟨j,hj⟩=j' := by
        apply (oldPaymentEquiv ord).injective
        exact ((oldPaymentEquiv ord).apply_symm_apply ⟨j,hj⟩).trans (Subtype.ext hj'.symm)
      change x (pin (eA ⟨j,hj⟩))=x (Sum.elim pin pF (ord.symm j))
      rw [he,(congrArg ord.symm hj').symm.trans (ord.symm_apply_apply (.inl j'))]
      rfl
    · change (if hj : j∈old then x (pin (eA ⟨j,hj⟩)) else x (pF (eK ⟨j,hj⟩)))=_
      rw [dite_eq_right hj]
      obtain ⟨j',hj'⟩ := (mem_fresh_slots_iff ord j).mp hj
      have he : eK ⟨j,hj⟩=j' := by
        apply (freshPaymentEquiv ord).injective
        exact ((freshPaymentEquiv ord).apply_symm_apply ⟨j,hj⟩).trans (Subtype.ext hj'.symm)
      change x (pF (eK ⟨j,hj⟩))=x (Sum.elim pin pF (ord.symm j))
      rw [he,(congrArg ord.symm hj').symm.trans (ord.symm_apply_apply (.inr j'))]
      rfl
  refine ⟨?_,?_⟩
  · have hAcheck : checkA=check := by
      funext R z
      simp only [checkA,check,oldAssayExistCheck]
      congr 1
      apply propext
      constructor
      · rintro ⟨f,hF,hT⟩
        let f' := f∘eA.symm
        refine ⟨f',?_,?_⟩
        · rcases hF with ⟨h1,h2,h3,h4,h5⟩
          refine ⟨h1,h2,h3,fun i j hij=>h4 _ _ (fun he=>hij (eA.symm.injective he)),?_⟩
          intro j
          simpa [f'] using h5 (eA.symm j)
        · simp only [pairedOldChecks,decide_eq_true_eq] at hT ⊢
          intro j
          simpa [f'] using hT (eA.symm j)
      · rintro ⟨f,hF,hT⟩
        refine ⟨f∘eA,?_,?_⟩
        · rcases hF with ⟨h1,h2,h3,h4,h5⟩
          exact ⟨h1,h2,h3,(fun i j hij=>h4 _ _ (fun he=>hij (eA.injective he))),fun j=>h5 (eA j)⟩
        · simp only [pairedOldChecks,decide_eq_true_eq] at hT ⊢
          exact fun j=>hT (eA j)
    unfold C
    rw [hAcheck]
    exact (checked_read_scope_accept_iff G check read
      (fun z=>True ∧ ∀ j,(pin∘eA) j∈z.1) x).mpr
      (by
        obtain ⟨⟨h1,h2⟩,h3⟩ := (checked_read_scope_accept_iff G check read
          (fun z=>∀ j,pin j∈z.1) x).mp hOld
        exact ⟨⟨h1,trivial,fun j=>h2 (eA j)⟩,h3⟩)
  · have h := actual_paid_rows_admit_the_mixed_chamber_event ban old read row
      (fun _=>q) (slot∘src) (by
        intro j u hu
        rw [(catalog_mem.mp (retainedSideCatalog_subset _ _ hu)).1]
        cases j with
        | inl j => exact j.1.elim
        | inr j => exact (hCats j).2.2)
      oldPin (pF∘eK) (fun _ u=>taggedAttachmentScopeEmbedding ban (u,false))
      x key hPA (by intro i u; exact hA i u)
      (hTime' ▸ hTime) (hTime' ▸ hUnit) (by
        intro j
        cases j with
        | inl j => exact j.1.elim
        | inr j =>
          change privateRowPass (row (.inr j)) q (x (pF (eK (freshPaymentEquiv ord j)))) _
          simpa only [eK,Equiv.symm_apply_apply,row,c,initialFreshRows,Sum.elim_inr,Function.comp_def]
            using hRows j)
    exact h

end
end JSP960.TrueFourCycle
