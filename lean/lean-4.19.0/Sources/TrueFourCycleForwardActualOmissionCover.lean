module

public import TrueFourCycleForwardMixedPartialMass
public import TrueFourCycleForwardNamedPositiveGeometry
public import TrueFourCycleForwardOmissionRoster
@[expose] public section

/-! The mixed positive-excess gate on the original clock array admits
a bounded omission roster. Its count and all its clock penalties are
paid outside the ordered simplex. The intermediate certificate uses
an arbitrary raw active trace; the production proof supplies the
actual shared-priority trace. -/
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

def forwardRawOmissionFiber
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (pivot : Offer) (key : Fin m ↪ OfferType os) (root : Fin m → Call Root g os B)
    (world : (OfferType os×Bool→ℝ) → Fin m → Bool)
    (skip : Finset (Fin m)) (k : ℕ) : Set (OfferType os×Bool→ℝ) :=
  {r |
      let get (i : Fin m) := twoRawForwardGetter (B:=B) (g:=g) (Root:=Root) pivot r (world r i)
      let block (i : Fin m) := (timed (get i) catalog nextCall k (root i) (r (key i,false))).1
      Function.Injective r ∧ StrictMono (fun i => r (key i,false)) ∧
      (∀ i,r (key i,false)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (get i) catalog nextCall k (root i) (r (key i,false))).2=true) ∧
      (∀ i,i∉skip → ∀ c o,Action.invoke c o∈block i → o.2.val∉forwardMixedBan pivot key) ∧
      (∀ i,i∉skip → ∀ j,j∉skip → ∀ c o d p,Action.read c o∈block i → Action.read d p∈block j →
        o.2.val=p.2.val → i=j ∧ c=d ∧ o=p)}

set_option maxHeartbeats 1900000 in
theorem true_named_bounded_extra_forward_measure_cover
    {Root R : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os) (hAway : ∀ i,(key i).val≠pivot)
    (caller : Fin m → Call Root g os B)
    (world : (OfferType os×Bool→ℝ) → Fin m → Bool)
    (k : ℕ) (seen : Finset ℕ) (d : ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : faceEdges pivot⊆within seen g.toFinset)
    (hCat : ∀ i,(caller i,key i)∈catalog (caller i))
    (hPrev : ∀ i : Fin m,∀ e∈(physicalCall (caller i)).focus,
      e∈faceEdges pivot ∨ ∃ j : Fin m,j < i ∧ e∈faceEdges (key j).val)
    (G : Finset Edge × Finset Edge) (raw : (OfferType os×Bool→ℝ)→List R)
    (mark : R→SharedDeleteMark Edge) (ty : R→Offer)
    (hSame : ∀ r,∀ p∈raw r,(mark p).faces=faceEdges (ty p))
    (cert : Set (OfferType os×Bool→ℝ))
    (hCert : ∀ r∈cert,
      let P := actualPresentation Root g os B hinit
      let get := fun i : Fin m => twoRawForwardGetter (B:=B) (g:=g) (Root:=Root) pivot r (world r i)
      Function.Injective r ∧ StrictMono (fun i => r (key i,false)) ∧
      (∀ i,r (key i,false)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (get i) catalog nextCall k (nextCall (caller i,key i)) (r (key i,false))).2=true) ∧
      (extraSnapshot P (faceEdges pivot) seen
        (forwardPaidCompilation P k (List.ofFn (mixedForwardNamedJob key caller get)))).card≤d ∧
      (∀ i : Fin m,∃ p∈activeTaggedDeleteTrace mark G (raw r),ty p=(key i).val)) :
    cert⊆⋃ skip∈forwardOmissionChoices m (38*d),
      forwardRawOmissionFiber pivot key (fun i => nextCall (caller i,key i)) world skip k := by
  classical
  intro r hr
  obtain ⟨hI,hOrder,hUnit,hPass,hExtra,hActive⟩ := hCert r hr
  obtain ⟨skip,hBound,hInvoke,hOwn⟩ := true_named_forward_omission_geometry hinit pivot key hAway
    caller r (world r) hOrder k seen hCanon hSeed hCat hPrev G (raw r) mark ty (hSame r) hActive
  apply Set.mem_iUnion.mpr
  refine ⟨skip,Set.mem_iUnion.mpr ⟨(mem_forwardOmissionChoices _ _ _).mpr
    (hBound.trans (Nat.mul_le_mul_left _ hExtra)),?_⟩⟩
  refine ⟨hI,hOrder,hUnit,hPass,?_,hOwn⟩
  intro i hi c o ho hf
  obtain ⟨hPivot,hName⟩ := hInvoke i hi c o ho
  rcases Finset.mem_insert.mp hf with hp|hp
  · exact hPivot hp
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hp
    exact hName j hj.symm

theorem true_named_forward_each_roster_mass
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (world : (OfferType os×Bool→ℝ) → Fin m → Bool)
    (skip : Finset (Fin m)) (k : ℕ) (hk : k≤B)
    (hNoParent : ∀ i,(caller i).history.back.length=0)
    (D : ℝ) (hD : 0<D) (β : ℝ≥0∞) (hβ : 1≤β)
    (hPriv : ∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
      callMass (reducedRoot (forwardMixedBan pivot key) (nextCall (caller i,key i))) k t ≤ β*weightENN D t) :
    PriorityClockLaw.clockMeasure clockMeasure
      (forwardRawOmissionFiber pivot key (fun i => nextCall (caller i,key i)) world skip k)≤
      (β^m*(ENNReal.ofReal (1+2*D))^skip.card) *
        (ENNReal.ofReal (timeBudget D))^m*((m.factorial : ℝ≥0∞)⁻¹) := by
  apply true_two_raw_retained_paid_forward hinit pivot key (fun i => nextCall (caller i,key i))
    world skip k _ _ _ (fun _ a => a) D hD β hβ hPriv
  · intro i
    have h0 := List.length_eq_zero_iff.mp (hNoParent i)
    change k+(((key i)::(caller i).history.back).take B).length≤B+1
    rw [h0,List.length_take,List.length_cons,List.length_nil]
    exact Nat.add_le_add hk (Nat.min_le_right B 1)
  · intro i
    rfl

end
end JSP960.TrueFourCycle
