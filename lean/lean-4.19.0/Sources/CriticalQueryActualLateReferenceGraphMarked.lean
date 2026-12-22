module

public import CriticalQueryActualLateReferencePhysicalSlots
public import CriticalQueryActualLateReferenceUnreadIID
public import CriticalQueryActualLateReferenceSigmaProduct
public import CriticalQueryActualLateCanonicalMarkedMixture
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def refMacroCountPath (R : Finset V) (W K : ℕ) (x : Finset V→Bool) : Path (IntegerAction W) K :=
  referenceGraphReportPath (physicalReferenceCountStep R W) K 0 x

omit [Fintype V] in
def refMacroExactMarkPath (R : Finset V) (W K : ℕ) (d : V) (x : Finset V→Bool) :
    Path (Finset (Fin (W+3)×Fin R.card)) K :=
  (pathEquiv (Finset (Fin (W+3)×Fin R.card)) K).symm (fun i=>
    (refMacroSlotSet R W x i.val).filter (fun u=>x (refMacroSlotPair R W d x i.val u)=true))

omit [Fintype V] in
theorem ref_macro_count_path_from_trace (R : Finset V) (W K : ℕ) (hW : R.card≤W+2)
    (hK : K≤R.card) (x y : Finset V→Bool) (h : refMacroTrace R K x=refMacroTrace R K y) :
    refMacroCountPath R W K x=refMacroCountPath R W K y := by
  apply frozen_path_eq_of_pointwise
  intro i
  unfold refMacroCountPath
  rw [reference_graph_path_pointwise,reference_graph_path_pointwise,zero_add]
  exact ref_macro_trace_preserves_counts R W K hW hK x y h i.val i.isLt

omit [Fintype V] in
theorem ref_macro_pair_address_from_trace (R : Finset V) (W K : ℕ)
    (x y : Finset V→Bool) (h : refMacroTrace R K x=refMacroTrace R K y)
    (d : V) (i : ℕ) (hi : i<K) (u : Fin (W+3)×Fin R.card) :
    refMacroSlotPair R W d x i u=refMacroSlotPair R W d y i u := by
  unfold refMacroSlotPair
  have hh := ref_macro_trace_preserves_ranks R K x y h
  rw [hh.1 i hi,hh.2 i hi.le]

set_option maxHeartbeats 1300000 in
theorem ref_macro_mark_path_joint_atoms (R : Finset V) (W K : ℕ) (hW : R.card≤W+2)
    (hK : K≤R.card) (d : V) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (a : Path (IntegerAction W) K)
    (b : Path (Finset (Fin (W+3)×Fin R.card)) K) :
    let P := bitField (E:=Finset V) q hq.le hq1.le
    eventProb P (fun x=>refMacroCountPath R W K x=a ∧ refMacroExactMarkPath R W K d x=b)=
      eventProb P (fun x=>refMacroCountPath R W K x=a)*
        (canonicalFullMarkerRef R.card K q hq.le hq1.le a).mass b := by
  classical
  let c := finiteCountCalendar K a
  let S := fun i=>lateOrdinalSurplusMask R.card 0 0 (finalHistory i [] (chronologicalFixedCounts c i)) (c i)
  let I := Σ i : Fin K,↥(S i.val)
  let P := bitField (E:=Finset V) q hq.le hq1.le
  let τ := refMacroTrace R K
  let C := refMacroCountPath R W K
  let B := refMacroExactMarkPath R W K d
  let cal := fun z=>∃ x,τ x=z ∧ C x=a
  let addr (z : List (Finset V×Bool)) (i : I) : Finset V :=
    if hz : cal z then refMacroSlotPair R W d (Classical.choose hz) i.1.val i.2.val else ∅
  let out := sigmaMarkedReadout (fun i : Fin K=>S i.val)
  have hCal (x : Finset V→Bool) : cal (τ x)↔C x=a := by
    constructor
    · rintro ⟨y,hy,hc⟩
      exact (ref_macro_count_path_from_trace R W K hW hK y x hy).symm.trans hc
    · intro h
      exact ⟨x,rfl,h⟩
  have hPair (x : Finset V→Bool) (hc : cal (τ x)) (i : I) :
      addr (τ x) i=refMacroSlotPair R W d x i.1.val i.2.val := by
    rw [show addr (τ x) i=refMacroSlotPair R W d (Classical.choose hc) i.1.val i.2.val by
      simp only [addr,dite_eq_left hc]]
    exact ref_macro_pair_address_from_trace R W K _ x (Classical.choose_spec hc).1 d i.1.val i.1.isLt i.2.val
  have hS (x : Finset V→Bool) (hc : cal (τ x)) (i : Fin K) : refMacroSlotSet R W x i.val=S i.val :=
    matching_actual_reference_mask R W K x a ((hCal x).mp hc) i.val i.isLt
  have hGeom (x : Finset V→Bool) (hc : cal (τ x)) :
      Function.Injective (addr (τ x)) ∧ ∀ i bb,(addr (τ x) i,bb)∉τ x := by
    let f : I→Σ i : Fin K,↥(refMacroSlotSet R W x i.val) := fun i=>⟨i.1,⟨i.2.val,(hS x hc i.1).symm ▸ i.2.property⟩⟩
    have hf : Function.Injective f := by
      intro i j h
      have hh := congrArg Sigma.fst h
      obtain ⟨i,u⟩:=i
      obtain ⟨j,v⟩:=j
      change i=j at hh
      subst j
      have hv : u.val=v.val := by
        have he := Sigma.mk.inj_iff.mp h
        have he2 := eq_of_heq he.2
        exact congrArg (fun z : ↥(refMacroSlotSet R W x i.val)=>z.val) he2
      exact congrArg (fun w : ↥(S i.val)=>(⟨i,w⟩ : I)) (Subtype.ext hv)
    refine ⟨?_,?_⟩
    · intro i j hij
      apply hf
      apply ref_macro_exact_slot_injective R W K hW hK x d
      simpa only [f,hPair x hc] using hij
    · intro i bb
      rw [hPair x hc]
      exact ref_macro_true_slot_unread R W K hW hK x d i.1.val i.1.isLt i.2.val
        ((hS x hc i.1).symm ▸ i.2.property) bb
  have H := reference_birth_calendar_unread_iid R R.toList (R.card+1) (K*(R.card+1)) addr cal q hq hq1
    (fun z=>out z=b) hGeom
  change eventProb P (fun x=>cal (τ x) ∧ out (x∘addr (τ x))=b)=
    eventProb (bitField (E:=I) q hq.le hq1.le) (fun z=>out z=b)*eventProb P (fun x=>cal (τ x)) at H
  have hOut (x : Finset V→Bool) (hx : cal (τ x)) : out (x∘addr (τ x))=B x := by
    unfold out B refMacroExactMarkPath sigmaMarkedReadout
    apply congrArg (pathEquiv (Finset (Fin (W+3)×Fin R.card)) K).symm
    funext i
    ext u
    rw [hS x hx i]
    simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,by simpa only [Function.comp_apply,hPair x hx] using hz⟩
    · rintro ⟨hu,he⟩
      refine ⟨⟨u,hu⟩,?_,rfl⟩
      simpa only [Function.comp_apply,hPair x hx] using he
  have hEvt : (fun x=>cal (τ x) ∧ out (x∘addr (τ x))=b)=(fun x=>C x=a ∧ B x=b) := by
    funext x
    apply propext
    constructor
    · rintro ⟨hx,hh⟩
      exact ⟨(hCal x).mp hx,(hOut x hx).symm.trans hh⟩
    · rintro ⟨hx,hh⟩
      have h := (hCal x).mpr hx
      exact ⟨h,(hOut x h).trans hh⟩
  have hAtom : eventProb (bitField (E:=I) q hq.le hq1.le) (fun z=>out z=b)=
      (canonicalFullMarkerRef R.card K q hq.le hq1.le a).mass b := by
    change eventProb (bitField (E:=I) q hq.le hq1.le) ((·=b) ∘ out)=_
    rw [←reference_event_mapLaw (bitField (E:=I) q hq.le hq1.le) out (·=b),reference_event_atom]
    exact congrArg (fun P : FiniteLaw (Path (Finset (Fin (W+3)×Fin R.card)) K)=>P.mass b)
      (sigma_mark_bit_field_product S q hq.le hq1.le)
  rw [hEvt,hAtom,show (fun x=>cal (τ x))=(fun x=>C x=a) from funext (fun x=>propext (hCal x)),mul_comm] at H
  exact H

/-- Complete graph-side reference law, in the same exact all-old-endpoints
coordinate encoding as the true adaptive host comparison. No source
labels and no approximate within-bin reconstruction enter this result. -/
theorem reference_graph_uncapped_exact_marked_path (R : Finset V) (W K : ℕ) (hW : R.card≤W+2)
    (hK : K≤R.card) (d : V) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    mapLaw (bitField (E:=Finset V) q hq.le hq1.le)
      (fun x=>(refMacroCountPath R W K x,refMacroExactMarkPath R W K d x))=
      join (pathLaw (referenceIntegerKernel q hq.le hq1.le (literalReferenceRemaining R.card)) [] K)
        (canonicalFullMarkerRef R.card K q hq.le hq1.le) := by
  classical
  let P := bitField (E:=Finset V) q hq.le hq1.le
  let count := refMacroCountPath R W K
  let mark := refMacroExactMarkPath R W K d
  have hCount : mapLaw P count=
      pathLaw (referenceIntegerKernel q hq.le hq1.le (literalReferenceRemaining R.card)) [] K :=
    reference_true_graph_uncapped_count_path R W K hW hK q hq hq1
  apply eqLaw_of_mass
  funext z
  obtain ⟨a,b⟩ := z
  have h := ref_macro_mark_path_joint_atoms R W K hW hK d q hq hq1 a b
  change (mapLaw P (fun x=>(count x,mark x))).mass (a,b)=_
  rw [←reference_event_atom (mapLaw P (fun x=>(count x,mark x))) (a,b),reference_event_mapLaw]
  change eventProb P (fun x=>(count x,mark x)=(a,b))=_
  simp only [Prod.mk.injEq]
  change eventProb P (fun x=>count x=a∧mark x=b)=
    (pathLaw (referenceIntegerKernel q hq.le hq1.le (literalReferenceRemaining R.card)) [] K).mass a*
      (canonicalFullMarkerRef R.card K q hq.le hq1.le a).mass b
  rw [←hCount,←reference_event_atom (mapLaw P count) a,reference_event_mapLaw]
  exact h

#print axioms reference_graph_uncapped_exact_marked_path
end
end JSP960.CriticalQuery.FixedSample

