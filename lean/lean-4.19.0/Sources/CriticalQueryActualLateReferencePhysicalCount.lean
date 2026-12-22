module

public import CriticalQueryActualLateReferenceRestriction
public import CriticalQueryReferenceActionHistory
public import CriticalQueryReferenceActionDecode
public import CriticalQueryReferenceFIFORowReadout
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem iid_path_law_is_bitfield (r : ℕ) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    (mapLaw (bitField (E:=Fin r) q hq hq1) (pathEquiv Bool r).symm)=iid q hq hq1 r := by
  have ht (h : List Bool) (n : ℕ) : pathLaw (fun _=>bern q hq hq1) h n=constantTape (bern q hq hq1) n := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih => simp only [pathLaw,constantTape,ih]; rfl
  apply eqLaw_of_mass
  funext w
  rw [show iid q hq hq1 r=constantTape (bern q hq hq1) r from ht [] r,constantTape_mass_prod]
  change (∑ x : Fin r→Bool,if (pathEquiv Bool r).symm x=w then
    (bitField q hq hq1).mass x else 0)=_
  rw [sum_eq_single (pathEquiv Bool r w)]
  · simp [bitField,bern,bernWeight]
  · intro b _ hb
    have hne : (pathEquiv Bool r).symm b≠w := fun h=>hb (by simpa only [Equiv.apply_symm_apply] using congrArg (pathEquiv Bool r) h)
    rw [ite_eq_right hne]
  · simp

omit [Fintype V] in
def physicalReferenceIntegerCount (R : Finset V) (W : ℕ) (s : RefFIFOState V) (x : Finset V→Bool) :
    IntegerAction W :=
  s.queue.head?.map (fun v=>
    ⟨min (W+2) ((R\s.found).filter (fun u=>x {v,u}=true)).card,(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩)

omit [Fintype V] in
def physicalReferenceCountStep (R : Finset V) (W : ℕ) (i : ℕ) (x : Finset V→Bool) :
    IntegerAction W := physicalReferenceIntegerCount R W (referenceActionState R (fun _=>True) x i) x

omit [Fintype V] in
def physicalReferenceCountKernel (R : Finset V) (W : ℕ)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (s : RefFIFOState V) : FiniteLaw (IntegerAction W) :=
  match s.queue with
  | [] => mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)
  | _::_ => mapLaw (iidPhysicalOffspring q hq hq1 (R\s.found).card W) some

set_option maxHeartbeats 800000 in
theorem physical_reference_count_given_tape
    (R : Finset V) (W i : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (x : Finset V→Bool) (E : IntegerAction W→Prop) :
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let s := referenceActionState R (fun _=>True) x i
    let T := referenceActionTape R (fun _=>True) i
    eventProb p (fun y=>T y=T x∧E (physicalReferenceCountStep R W i y))=
      eventProb p (fun y=>T y=T x)*eventProb (physicalReferenceCountKernel R W q hq.le hq1.le s) E := by
  classical
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let s := referenceActionState R (fun _=>True) x i
  let T := referenceActionTape R (fun _=>True) i
  have hE : (fun y=>T y=T x∧E (physicalReferenceCountStep R W i y))=
      (fun y=>T y=T x∧E (physicalReferenceIntegerCount R W s y)) := by
    funext y
    apply propext
    constructor <;> rintro ⟨ht,he⟩ <;> refine ⟨ht,?_⟩
    · have hs : referenceActionState R (fun _=>True) y i=s :=
        referenceActionState_known R (fun _=>True) i y x ht
      simpa only [physicalReferenceCountStep,hs] using he
    · have hs : referenceActionState R (fun _=>True) y i=s :=
        referenceActionState_known R (fun _=>True) i y x ht
      simpa only [physicalReferenceCountStep,hs] using he
  dsimp only
  change eventProb p (fun y=>T y=T x∧E (physicalReferenceCountStep R W i y))=
    eventProb p (fun y=>T y=T x)*eventProb (physicalReferenceCountKernel R W q hq.le hq1.le s) E
  rw [hE]
  cases hQ : s.queue with
  | nil =>
    simp only [physicalReferenceIntegerCount,hQ,List.head?_nil,Option.map_none,physicalReferenceCountKernel]
    rw [reference_event_mapLaw]
    by_cases he : E none
    · simp [he,eventProb,nilLaw]
      apply sum_congr rfl
      intro y _
      by_cases hy : T y=T x <;> simp only [hy,ite_eq_left]
    · simp [he,eventProb]
  | cons v L =>
    let S := R\s.found
    let I : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let f : (↥S→Bool)→IntegerAction W := fun b=>some
      (clippedPhysicalBitCount W S.card ((pathEquiv Bool S.card).symm (b∘I)))
    have hEval (y : Finset V→Bool) :
        physicalReferenceIntegerCount R W s y=f (fun a=>y {v,a.val}) := by
      unfold physicalReferenceIntegerCount f
      simp only [hQ,List.head?_cons,Option.map_some]
      change some _=some _
      apply congrArg some
      apply Fin.ext
      change min (W+2) ((R\s.found).filter (fun u=>y {v,u}=true)).card=
        min (W+2) (∑ i : Fin S.card,if pathEquiv Bool S.card ((pathEquiv Bool S.card).symm
          ((fun a : ↥S=>y {v,a.val}) ∘ I)) i then 1 else 0)
      rw [Equiv.apply_symm_apply]
      congr 1
      calc
        _=(∑ a : ↥S,if y {v,a.val} then (1:ℕ) else 0) := by
          rw [sum_coe_sort S (fun u=>if y {v,u} then (1:ℕ) else 0),←sum_filter]
          simp [S]
        _=_ := (Fintype.sum_equiv I _ _ (fun _=>rfl)).symm
    simp_rw [hEval]
    have hc := referenceActionState_clean R (fun _=>True) x i
    have hD : s.found=s.processed∪s.queue.toFinset := hc.all
    have hv : v∈s.found := by rw [hD,hQ]; simp
    have hNo : v∉S := fun h=>(mem_sdiff.mp h).2 hv
    have hvp : v∉s.processed := by
      intro hz
      have hm : v∈s.queue.toFinset := by simp [hQ]
      exact disjoint_left.mp hc.disjoint hz hm
    have hd : Disjoint S s.processed := disjoint_left.mpr (fun a ha hb=>
      (mem_sdiff.mp ha).2 (by rw [hD]; exact mem_union_left _ hb))
    let n := referenceActionTime R (fun _=>True) x i
    have hFib (y : Finset V→Bool) : T y=T x ↔
      (referenceFullFIFO R).readTrace y n refFIFOStart=(referenceFullFIFO R).readTrace x n refFIFOStart :=
      ⟨fun hy=>((referenceActionTape_fiber R (fun _=>True) i x y).mp hy.symm).symm,
        fun hy=>((referenceActionTape_fiber R (fun _=>True) i x y).mpr hy.symm).symm⟩
    have hf := reference_fifo_next_birth_row_iid R R.toList (R.card+1) n q hq hq1 x v S hNo
      hc.scan hvp hd (fun b=>E (f b))
    change eventProb p (fun y=>(referenceFullFIFO R).readTrace y n refFIFOStart=
          (referenceFullFIFO R).readTrace x n refFIFOStart ∧ E (f (fun a=>y {v,a.val}))) /
        eventProb p (fun y=>(referenceFullFIFO R).readTrace y n refFIFOStart=
          (referenceFullFIFO R).readTrace x n refFIFOStart)=
      eventProb (bitField (E:=↥S) q hq.le hq1.le) (fun b=>E (f b)) at hf
    simp_rw [←hFib] at hf
    have hz : 0<eventProb p (fun y=>T y=T x) :=
      eventProb_of_positive_atom p _ x rfl (er_bit_atom_positive hq hq1 x)
    have hProd := (div_eq_iff hz.ne').mp hf
    rw [hProd,mul_comm]
    congr 1
    have hx := reference_bitfield_reindex I q hq.le hq1.le
      (fun z=>E (some (clippedPhysicalBitCount W S.card ((pathEquiv Bool S.card).symm z))))
    change eventProb (bitField (E:=↥S) q hq.le hq1.le) (fun b=>E (f b))=_ at hx
    rw [hx]
    simp only [physicalReferenceCountKernel,hQ,iidPhysicalOffspring]
    rw [reference_event_mapLaw,reference_event_mapLaw,
      ←iid_path_law_is_bitfield S.card q hq.le hq1.le,reference_event_mapLaw]
    rfl

#print axioms physical_reference_count_given_tape
end
end JSP960.CriticalQuery.FixedSample

