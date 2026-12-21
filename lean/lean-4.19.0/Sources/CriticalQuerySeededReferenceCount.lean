module

public import CriticalQuerySeededReferenceFresh
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def seededReferenceCountStep (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (W i : ℕ) (x : Finset V→Bool) : IntegerAction W :=
  let s := seededReferenceState R roots gate x i
  if gate s then physicalReferenceIntegerCount R W s x else none

omit [Fintype V] in
def seededReferenceCountKernel (R : Finset V) (gate : RefFIFOState V→Prop) (W : ℕ)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) (s : RefFIFOState V) : FiniteLaw (IntegerAction W) :=
  if gate s then physicalReferenceCountKernel R W q hq hq1 s
  else mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)

set_option maxHeartbeats 800000 in
theorem seeded_reference_count_given_tape
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (gate : RefFIFOState V→Prop) (W i : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (x : Finset V→Bool) (E : IntegerAction W→Prop) :
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let s := seededReferenceState R roots gate x i
    let T := seededReferenceTape R roots gate i
    eventProb p (fun y=>T y=T x∧E (seededReferenceCountStep R roots gate W i y))=
      eventProb p (fun y=>T y=T x)*eventProb (seededReferenceCountKernel R gate W q hq.le hq1.le s) E := by
  classical
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let s := seededReferenceState R roots gate x i
  let T := seededReferenceTape R roots gate i
  have hE : (fun y=>T y=T x∧E (seededReferenceCountStep R roots gate W i y))=
      (fun y=>T y=T x∧E (if gate s then physicalReferenceIntegerCount R W s y else none)) := by
    funext y
    apply propext
    constructor <;> rintro ⟨ht,he⟩ <;> refine ⟨ht,?_⟩
    · have hs : seededReferenceState R roots gate y i=s :=
        seededReferenceState_known R roots gate i y x ht
      simpa only [seededReferenceCountStep,hs] using he
    · have hs : seededReferenceState R roots gate y i=s :=
        seededReferenceState_known R roots gate i y x ht
      simpa only [seededReferenceCountStep,hs] using he
  dsimp only
  change eventProb p (fun y=>T y=T x∧E (seededReferenceCountStep R roots gate W i y))=
    eventProb p (fun y=>T y=T x)*eventProb (seededReferenceCountKernel R gate W q hq.le hq1.le s) E
  rw [hE]
  by_cases hGate : gate s
  swap
  · simp only [if_neg hGate,seededReferenceCountKernel]
    rw [reference_event_mapLaw]
    by_cases he : E none
    · simp [he,eventProb,nilLaw]
      apply sum_congr rfl
      intro y _
      by_cases hy : T y=T x <;> simp only [hy,if_pos,if_neg]
    · simp [he,eventProb,nilLaw]
  simp only [if_pos hGate,seededReferenceCountKernel]
  cases hQ : s.queue with
  | nil =>
    simp only [physicalReferenceIntegerCount,hQ,List.head?_nil,Option.map_none,physicalReferenceCountKernel]
    rw [reference_event_mapLaw]
    by_cases he : E none
    · simp [he,eventProb,nilLaw]
      apply sum_congr rfl
      intro y _
      by_cases hy : T y=T x <;> simp only [hy,if_pos,if_neg]
    · simp [he,eventProb,nilLaw]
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
    have hc := seededReferenceState_clean R roots hRoots hND gate x i
    have hD : s.found=s.processed∪s.queue.toFinset := hc.all
    have hv : v∈s.found := by rw [hD,hQ]; simp
    have hNo : v∉S := fun h=>(mem_sdiff.mp h).2 hv
    have hvp : v∉s.processed := by
      intro hz
      have hm : v∈s.queue.toFinset := by simp [hQ]
      exact disjoint_left.mp hc.disjoint hz hm
    have hd : Disjoint S s.processed := disjoint_left.mpr (fun a ha hb=>
      (mem_sdiff.mp ha).2 (by rw [hD]; exact mem_union_left _ hb))
    let n := seededReferenceTime R roots gate x i
    have hFib (y : Finset V→Bool) : T y=T x ↔
      (seededReferenceFIFO R).readTrace y n (seededReferenceStart roots)=(seededReferenceFIFO R).readTrace x n (seededReferenceStart roots) :=
      ⟨fun hy=>((seededReferenceTape_fiber R roots gate i x y).mp hy.symm).symm,
        fun hy=>((seededReferenceTape_fiber R roots gate i x y).mpr hy.symm).symm⟩
    have hf := seeded_reference_fifo_next_birth_row_iid R roots n q hq hq1 x v S hNo
      hc.scan hvp hd (fun b=>E (f b))
    change eventProb p (fun y=>(seededReferenceFIFO R).readTrace y n (seededReferenceStart roots)=
          (seededReferenceFIFO R).readTrace x n (seededReferenceStart roots) ∧ E (f (fun a=>y {v,a.val}))) /
        eventProb p (fun y=>(seededReferenceFIFO R).readTrace y n (seededReferenceStart roots)=
          (seededReferenceFIFO R).readTrace x n (seededReferenceStart roots))=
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


#print axioms seeded_reference_count_given_tape
end
end JSP960.CriticalQuery.FixedSample
