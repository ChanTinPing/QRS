module

public import TrueFourCycleForwardMixedPartialMass
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.Eager
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

abbrev ClockWithout {I : Type*} (off : I) := {u : I // u≠off}

def fillOffClock {I : Type*} (off : I) (t : ℝ) (r : ClockWithout off→ℝ) (u : I) : ℝ := by
  classical
  exact if h : u=off then t else r ⟨u,h⟩

/-- The fixed OFF coordinate is deleted from the probability space of
the main term. Neither a named time nor any private retained candidate
can access it after pivot pruning. Hence there is no factor 2m here. -/
theorem off_fixed_two_raw_retained_paid_forward
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : OfferType os) (offFlag : Bool) (value : ℝ)
    (key : Fin m ↪ OfferType os) (root : Fin m→Call Root g os B)
    (hAway : ∀ i,key i≠pivot)
    (world : (OfferType os×Bool→ℝ)→Fin m→Bool)
    (skip : Finset (Fin m)) (k : ℕ)
    (hDepth : ∀ i,k+(root i).history.back.length≤B+1)
    (hParent : ∀ i,(physicalCall (root i)).parent=some (key i).val)
    (cert : Set (ClockWithout (pivot,offFlag)→ℝ))
    (hCert : ∀ r∈cert,
      let x := fillOffClock (pivot,offFlag) value r
      let get (i : Fin m) := twoRawForwardGetter (B:=B) (g:=g) (Root:=Root) pivot.val x (world x i)
      let block (i : Fin m) := (timed (get i) catalog nextCall k (root i) (x (key i,false))).1
      Function.Injective x ∧ StrictMono (fun i=>x (key i,false)) ∧
      (∀ i,x (key i,false)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (get i) catalog nextCall k (root i) (x (key i,false))).2=true) ∧
      (∀ i,i∉skip → ∀ c o,Action.invoke c o∈block i → o.2.val∉forwardMixedBan pivot.val key) ∧
      (∀ i,i∉skip → ∀ j,j∉skip → ∀ c o d p,Action.read c o∈block i → Action.read d p∈block j →
        o.2.val=p.2.val → i=j ∧ c=d ∧ o=p))
    (D : ℝ) (hD : 0<D) (β : ℝ≥0∞) (hβ : 1≤β)
    (hPriv : ∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
      callMass (reducedRoot (forwardMixedBan pivot.val key) (root i)) k t≤β*weightENN D t) :
    PriorityClockLaw.clockMeasure clockMeasure cert≤
      (β^m*(ENNReal.ofReal (1+2*D))^skip.card) *
        (ENNReal.ofReal (timeBudget D))^m*((m.factorial:ℝ≥0∞)⁻¹) := by
  classical
  let off := (pivot,offFlag)
  let I := ClockWithout off
  let ban := forwardMixedBan pivot.val key
  let sub := trimOffers os ban
  let c (i : Fin m) := reducedRoot ban (root i)
  let SA := Address Unit g sub B
  have hNamed (j : Σ _ : Fin 1,Fin m) : (forwardMixedKey key) j≠off := by
    intro hj
    exact hAway j.2 (congrArg Prod.fst hj)
  let key' : (Σ _ : Fin 1,Fin m)↪I :=
    ⟨fun j=>⟨(forwardMixedKey key) j,hNamed j⟩,fun _ _ h=>
      (forwardMixedKey key).injective (congrArg Subtype.val h)⟩
  have hReduced (T : OfferType sub) : (thinType ban T,false)≠off := by
    intro he
    have hEq : T.val=pivot.val := congrArg (fun x : OfferType os×Bool=>x.1.val) he
    exact ((mem_trim_iff os ban T.val).mp (List.mem_toFinset.mp T.property)).2
      (by rw [hEq]; exact Finset.mem_insert_self _ _)
  let kind (p : Σ _ : Fin m,SA) : freeIndices key' :=
    ⟨⟨(thinType ban p.2.2,false),hReduced p.2.2⟩,by
      rintro ⟨a,ha⟩
      exact (forwardMixedFree pivot.val key p.2.2).property
        ⟨a,congrArg Subtype.val ha⟩⟩
  let children (_ : Fin m) (a : SA) := catalog (nextCall a)
  let roots (i : Fin m) : List SA := if i∈skip then [] else catalog (c i)
  refine forward_partial_named_clock_payment key' skip children roots (fun _=>k) kind cert
    ?_ D hD β hβ ?_
  · intro r hr y
    let x := fillOffClock off value r
    obtain ⟨hI,hMono,hUnit,hPass,hInvoke,hRead⟩ := hCert r hr
    have hX (j : Fin m) : x (key j,false)=y.1 0 j := by
      change x ((forwardMixedKey key) ⟨0,j⟩)=r (key' ⟨0,j⟩)
      simp [x,fillOffClock,hNamed,key']
      rfl
    refine ⟨?_,?_,?_⟩
    · intro a b hab
      rw [←hX,←hX]
      exact hMono hab
    · intro j
      rw [←hX]
      exact hUnit j
    · have hF := retained_mixed_forward_certified hinit pivot.val key root x hI (world x)
        skip k hDepth hParent hPass hInvoke hRead
      let lift : freeIndices key' ↪ (OfferType os×Bool) :=
        ⟨fun a=>a.val.val,fun _ _ h=>Subtype.ext (Subtype.ext h)⟩
      let run (j : Fin m) (_ : Unit) :=
        (Eager.scanner (children j) k (x (key j,false)) (roots j)).run
          (fun a=>x (thinType ban a.2,false))
      have hFR : certifiedFiber run (fun p=>(thinType ban p.2.2,false)) () := by
        refine ⟨hF.1,?_,?_⟩
        · intro j
          apply List.Nodup.of_map (f:=fun p : OfferType os×Bool=>p.1.val)
          simpa only [List.map_map,Function.comp_def,run,children,roots,c,kind,ban,thinType] using hF.2.1 j
        · intro j l hne
          apply List.disjoint_left.mpr
          intro T hTj hTl
          have hRaw (q : Fin m)
              (hM : T∈((run q ()).1.map (fun a=>(thinType ban a.2,false)))) :
              T.1.val∈((run q ()).1.map (fun a=>a.2.val)) := by
            obtain ⟨a,ha,he⟩ := List.mem_map.mp hM
            exact List.mem_map.mpr ⟨a,ha,congrArg (fun z : OfferType os×Bool=>z.1.val) he⟩
          exact List.disjoint_left.mp (hF.2.2 j l hne) (hRaw j hTj) (hRaw l hTl)
      apply forward_certifiedFiber_change_clock_key run _ _ kind lift (fun _=>rfl) () y ?_ hFR
      intro j
      dsimp [run]
      rw [hX]
      congr 1
      funext a
      change x (thinType ban a.2,false)=r (kind ⟨j,a⟩).val
      simp [x,fillOffClock,hReduced,kind]
  · intro j hj t ht
    simp only [roots,ite_eq_right hj,children]
    change callMass (c j) k t ≤ β*weightENN D t
    exact hPriv j t ht

#print axioms off_fixed_two_raw_retained_paid_forward
end
end JSP960.TrueFourCycle
