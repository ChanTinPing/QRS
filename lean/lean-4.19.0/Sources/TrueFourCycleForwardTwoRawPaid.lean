module

public import TrueFourCycleForwardPivotTransport
public import TrueFourCycleForwardNamedPayment
@[expose] public section

/-! The actual two-world raw array, including both independent pivot
clocks, is bounded by the paid trimmed-clock law. This uses a marginal
of the original product measure, not a conditional law after selecting
a particular nonempty conforming class. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem erased_tape_pullback_measure_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {π : X→Y} (h : MeasurePreserving π μ ν) (A : Set Y) :
    μ (π ⁻¹' A)≤ν A := by
  calc
    _ ≤ μ (π ⁻¹' toMeasurable ν A) := measure_mono (preimage_mono (subset_toMeasurable ν A))
    _ = ν (toMeasurable ν A) := h.measure_preimage (measurableSet_toMeasurable ν A).nullMeasurableSet
    _ = _ := measure_toMeasurable A

def twoRawForwardGetter {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (pivot : Offer) (r : OfferType os×Bool→ℝ) (world : Bool)
    (o : Address Root g os B) : ℝ :=
  r (o.2,world && decide (o.2.val=pivot))

theorem twoRawForwardGetter_off_gate {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (pivot : Offer) (r : OfferType os×Bool→ℝ) (world : Bool)
    (o : Address Root g os B) (h : o.2.val≠pivot) :
    twoRawForwardGetter pivot r world o=r (o.2,false) := by simp [twoRawForwardGetter,h]

set_option maxHeartbeats 1500000 in
theorem true_two_raw_clean_forward_paid
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os) (hAway : ∀ i,(key i).val≠pivot)
    (caller : Fin m → Call Root g os B)
    (hNoParent : ∀ i,(physicalCall (caller i)).parent=none)
    (world : (OfferType os×Bool→ℝ) → Fin m → Bool)
    (k : ℕ) (seen : Finset ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : faceEdges pivot⊆within seen g.toFinset)
    (hCat : ∀ i,(caller i,key i)∈catalog (caller i))
    (hPrev : ∀ i : Fin m,∀ e∈(physicalCall (caller i)).focus,
      e∈faceEdges pivot ∨ ∃ j : Fin m,j < i ∧ e∈faceEdges (key j).val)
    (hDepth : k≤B)
    (cert : Set (OfferType os×Bool→ℝ))
    (hCert : ∀ r∈cert,
      let P := actualPresentation Root g os B hinit
      let get := fun i : Fin m => twoRawForwardGetter (B:=B) (g:=g) (Root:=Root) pivot r (world r i)
      Function.Injective r ∧ StrictMono (fun i => r (key i,false)) ∧
      (∀ i,r (key i,false)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (get i) catalog nextCall k (nextCall (caller i,key i)) (r (key i,false))).2=true) ∧
      extraSnapshot P (faceEdges pivot) seen
        (forwardPaidCompilation P k (List.ofFn (mixedForwardNamedJob key caller get)))=∅)
    (D : ℝ) (hD : 0<D) (β : ℝ≥0∞) :
    let ban : Finset Offer := {pivot}
    let sub := trimOffers os ban
    let key' := avoidPivotKey pivot key hAway
    let c := fun i : Fin m => rootCall (g:=g) (os:=sub) (L:=B) () (caller i).focus
    (∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
      callMass (reducedRoot (forwardNamedBan key') (nextCall (c i,key' i))) k t≤β*weightENN D t) →
    PriorityClockLaw.clockMeasure clockMeasure cert≤
      β^m*(ENNReal.ofReal (timeBudget D))^m*((m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro ban sub key' c hPair
  let lift : OfferType sub ↪ OfferType os×Bool :=
    ⟨fun T => (thinType ban T,false),fun a b h =>
      Subtype.ext (congrArg (fun v : OfferType os×Bool => v.1.val) h)⟩
  let π (r : OfferType os×Bool→ℝ) : OfferType sub→ℝ := r ∘ lift
  let hS (T : Offer) (hT : T∈sub) : Eligible g T := hinit T ((mem_trim_iff os ban T).mp hT).1
  let Q := actualPresentation Unit g sub B hS
  let F : Set (OfferType sub→ℝ) := {x |
      Function.Injective x ∧ StrictMono (fun i => x (key' i)) ∧
      (∀ i,x (key' i)∈Icc (0:ℝ) 1) ∧
      (∀ i,(timed (fun a : Address Unit g sub B => x a.2) catalog nextCall k
        (nextCall (c i,key' i)) (x (key' i))).2=true) ∧
      extraSnapshot Q (faceEdges pivot) seen
        (forwardPaidCompilation Q k (List.ofFn (forwardNamedJob key' c x)))=∅}
  have hPr : MeasurePreserving π (PriorityClockLaw.clockMeasure clockMeasure)
      (PriorityClockLaw.clockMeasure clockMeasure) :=
    clock_marginal_embedding clockMeasure lift
  have hCat' (i : Fin m) : (c i,key' i)∈catalog (c i) := by
    refine catalog_mem.mpr ⟨rfl,?_⟩
    have hPr := (catalog_mem.mp (hCat i)).2
    have hc : (physicalCall (c i)).focus=(physicalCall (caller i)).focus := rfl
    have hp : (physicalCall (c i)).parent=none := rfl
    rw [hc,hp,←hNoParent i]
    exact hPr
  have hd (i : Fin m) : k+(nextCall (c i,key' i)).history.back.length≤B+1 := by
    have hP : (nextCall (c i,key' i)).history.back.length≤1 := by
      simp [nextCall,c,rootCall,History.push,History.empty]
    omega
  have hMeas : PriorityClockLaw.clockMeasure clockMeasure F≤_ :=
    clean_forward_named_probability hS key' c k seen (faceEdges pivot) hCanon hSeed
      (fun T hT => by
        have hAway' := ((mem_trim_iff os ban T).mp hT).2
        cases h : enabled (faceEdges pivot) T with
        | true => rfl
        | false => exact (hAway' (Finset.mem_singleton.mpr
            ((single_pivot_seed_disables_only_itself pivot T).mp h))).elim)
      hCat' (fun i e he => hPrev i e he) hd F (fun _ h => h) D hD β hPair
  have hCover : cert⊆π ⁻¹' F := by
    intro r hr
    obtain ⟨hR,hOrder,hUnit,hPos,hZero⟩ := hCert r hr
    let get (i : Fin m) : Address Root g os B→ℝ := twoRawForwardGetter pivot r (world r i)
    let x (T : OfferType os) := r (T,false)
    have hx : Function.Injective x := fun a b h => congrArg Prod.fst (hR h)
    have hGet (i : Fin m) (a : Address Root g os B) (h : a.2.val≠pivot) : get i a=x a.2 :=
      twoRawForwardGetter_off_gate pivot r (world r i) a h
    have hTie (i : Fin m) (d : Call Root g os B) (a : Address Root g os B)
        (ha : a∈catalog d) (b : Address Root g os B) (hb : b∈catalog d)
        (eq : get i a=get i b) : a=b := by
      have he : a.2=b.2 := congrArg Prod.fst (hR eq)
      exact Prod.ext ((catalog_mem.mp ha).1.trans (catalog_mem.mp hb).1.symm) he
    obtain ⟨_,hNo,hPol⟩ := true_clean_forward_pivot_transport hinit pivot key hAway caller
      hNoParent get x hx hGet hTie hOrder k seen hCanon hSeed hCat hPrev hZero
    change π r∈F
    exact ⟨hR.comp lift.injective,hOrder,hUnit,fun i => (hPol i).symm.trans (hPos i),hNo⟩
  exact (measure_mono hCover).trans ((erased_tape_pullback_measure_le hPr F).trans hMeas)

end
end JSP960.TrueFourCycle
