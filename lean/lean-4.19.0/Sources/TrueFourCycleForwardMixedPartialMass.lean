module

public import TrueFourCycleForwardMixedPartialReplay
public import TrueFourCycleForwardPartialPayment
public import BookPrivateCavityShapeReplayMass
@[expose] public section

/-! Mixed two-world upper on a fixed omission roster. Kept assays run
on the common complement of every named birth type and the pivot.
Original physical clocks, including both independent pivot copies,
remain in the product probability space. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def forwardMixedKey {m : ℕ} {os : List Offer} (key : Fin m ↪ OfferType os) :
    (Σ _ : Fin 1,Fin m) ↪ (OfferType os×Bool) :=
  (forwardSinglePacket key).trans
    ⟨fun T => (T,false),fun _ _ h => congrArg Prod.fst h⟩

def forwardMixedFree {m : ℕ} {os : List Offer}
    (pivot : Offer) (key : Fin m ↪ OfferType os) :
    OfferType (trimOffers os (forwardMixedBan pivot key)) ↪ freeIndices (forwardMixedKey key) where
  toFun T := ⟨(thinType _ T,false),by
    rintro ⟨a,ha⟩
    have hOff := ((mem_trim_iff os (forwardMixedBan pivot key) T.val).mp
      (List.mem_toFinset.mp T.property)).2
    have hk : (key a.2).val=T.val := congrArg (fun w : OfferType os×Bool => w.1.val) ha
    exact hOff (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a.2,Finset.mem_univ _,hk⟩))⟩
  inj' := fun a b h => Subtype.ext (congrArg (fun T : freeIndices (forwardMixedKey key) => T.val.1.val) h)

set_option maxHeartbeats 1500000 in
theorem true_two_raw_retained_paid_forward
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os) (root : Fin m → Call Root g os B)
    (world : (OfferType os×Bool→ℝ) → Fin m → Bool)
    (skip : Finset (Fin m)) (k : ℕ)
    (hDepth : ∀ i,k+(root i).history.back.length≤B+1)
    (hParent : ∀ i,(physicalCall (root i)).parent=some (key i).val)
    (cert : Set (OfferType os×Bool→ℝ))
    (hCert : ∀ r∈cert,let get (i : Fin m) := twoRawForwardGetter (B:=B) (g:=g) (Root:=Root) pivot r (world r i)
      let block (i : Fin m) := (timed (get i) catalog nextCall k (root i) (r (key i,false))).1
      Function.Injective r ∧ StrictMono (fun i => r (key i,false)) ∧
      (∀ i,r (key i,false)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (get i) catalog nextCall k (root i) (r (key i,false))).2=true) ∧
      (∀ i,i∉skip → ∀ c o,Action.invoke c o∈block i → o.2.val∉forwardMixedBan pivot key) ∧
      (∀ i,i∉skip → ∀ j,j∉skip → ∀ c o d p,Action.read c o∈block i → Action.read d p∈block j →
        o.2.val=p.2.val → i=j ∧ c=d ∧ o=p))
    (D : ℝ) (hD : 0<D) (β : ℝ≥0∞) (hβ : 1≤β)
    (hPriv : ∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
      callMass (reducedRoot (forwardMixedBan pivot key) (root i)) k t ≤ β*weightENN D t) :
    PriorityClockLaw.clockMeasure clockMeasure cert≤
      (β^m*(ENNReal.ofReal (1+2*D))^skip.card) *
        (ENNReal.ofReal (timeBudget D))^m*((m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  let ban := forwardMixedBan pivot key
  let sub := trimOffers os ban
  let c (i : Fin m) := reducedRoot ban (root i)
  let SA := Address Unit g sub B
  let kind (p : Σ _ : Fin m,SA) := forwardMixedFree pivot key p.2.2
  let children (_ : Fin m) (a : SA) := catalog (nextCall a)
  let roots (i : Fin m) : List SA := if i∈skip then [] else catalog (c i)
  refine forward_partial_named_clock_payment (forwardMixedKey key) skip children roots (fun _ => k) kind
    cert ?_ D hD β hβ ?_
  · intro r hr y
    obtain ⟨hI,hMono,hUnit,hPass,hInvoke,hRead⟩ := hCert r hr
    refine ⟨hMono,hUnit,?_⟩
    have hF := retained_mixed_forward_certified hinit pivot key root r hI (world r) skip k hDepth
      hParent hPass hInvoke hRead
    let lift : freeIndices (forwardMixedKey key) ↪ (OfferType os×Bool) :=
      ⟨Subtype.val,Subtype.val_injective⟩
    let run (i : Fin m) (_ : Unit) :=
      (Eager.scanner (children i) k (r (key i,false)) (roots i)).run
        (fun a => r (thinType ban a.2,false))
    have hFR : certifiedFiber run (fun p => (thinType ban p.2.2,false)) () := by
      refine ⟨hF.1,?_,?_⟩
      · intro i
        apply List.Nodup.of_map (f:=fun p : OfferType os×Bool => p.1.val)
        simpa only [List.map_map,Function.comp_def,run,children,roots,c,kind,ban,thinType] using hF.2.1 i
      · intro i j hne
        apply List.disjoint_left.mpr
        intro T hTi hTj
        have hRaw (k' : Fin m)
            (hM : T∈((run k' ()).1.map (fun a => (thinType ban a.2,false)))) :
            T.1.val∈((run k' ()).1.map (fun a => a.2.val)) := by
          obtain ⟨p,hp,he⟩ := List.mem_map.mp hM
          exact List.mem_map.mpr ⟨p,hp,congrArg (fun w : OfferType os×Bool => w.1.val) he⟩
        exact List.disjoint_left.mp (hF.2.2 i j hne) (hRaw i hTi) (hRaw j hTj)
    exact forward_certifiedFiber_change_clock_key run _ _ kind lift (fun _ => rfl) () y
      (fun _ => rfl) hFR
  · intro i hi t ht
    simp only [roots,ite_eq_right hi,children]
    change callMass (c i) k t ≤ β*weightENN D t
    exact hPriv i t ht

end
end JSP960.TrueFourCycle
