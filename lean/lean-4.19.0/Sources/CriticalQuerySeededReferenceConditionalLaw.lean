module

public import CriticalQuerySeededReferenceProduction
public import CriticalQuerySeededReferenceUnreadGlobal
public import CriticalQueryActualLateNativeReferenceTailFibre
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section
theorem seeded_eventProb_filter {X : Type*} [Fintype X] (K : FiniteLaw X) (B : X→Prop) [DecidablePred B] :
    eventProb K B=∑ x∈univ.filter B,K.mass x := by
  unfold eventProb
  rw [sum_filter]
  exact sum_congr rfl (fun x _=>by by_cases hx : B x <;> simp [hx])

variable {V : Type*} [Fintype V] [DecidableEq V]

def seededPinClause {Z : Finset (Finset V)} (A : (↥Z→Bool)→Prop) (x : Finset V→Bool) : Prop :=
  A (fun e : ↥Z=>x e.val)

theorem seeded_pin_probability (Z : Finset (Finset V)) (A : (↥Z→Bool)→Prop)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    eventProb (bitField (E:=Finset V) q hq hq1) (seededPinClause A) =
      eventProb (bitField (E:=↥Z) q hq hq1) A := eventProb_bit_restrict Z q hq hq1 A

theorem seeded_reference_conditioned_path_law_to_plain
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W H : ℕ)
    (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2) (hH : 0<H) (hHT : H≤T)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (hSub : (R.card:ℝ)*q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le hq1.le) A) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le hq1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A)
      (by rwa [seeded_pin_probability])
    let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
    EventTVBound (mapLaw Q out).mass
      (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H).mass
      (seededReferenceProductionDebt R.card roots.length T W H q μ) := by
  intro μ P Q out U
  let L := pathLaw (forestPlantedVisibleKernel roots.length W μ (by dsimp [μ]; positivity)) [] H
  have hSum (K : FiniteLaw (Path (IntegerAction W) H)) :
      (∑ x∈U,K.mass x)=eventProb K (fun x=>x∈U) := by
    rw [seeded_eventProb_filter K (fun x=>x∈U)]
    congr 1
    ext a
    simp
  have hMap : (∑ x∈U,(mapLaw Q out).mass x)=
      ∑ y∈univ.filter (fun y=>out y∈U),Q.mass y := by
    rw [hSum]
    have h := reference_event_mapLaw Q out (fun x=>x∈U)
    change eventProb (mapLaw Q out) (fun x=>x∈U)=eventProb Q (fun x=>out x∈U) at h
    exact h.trans (seeded_eventProb_filter Q (fun x=>out x∈U))
  have hEq : (fun y=>seededPinClause A y ∧ y∈univ.filter (fun y=>out y∈U))=
      (fun y=>A (fun e : ↥Z=>y e.val)∧out y∈U) := by
    funext y
    simp [seededPinClause]
  change |(∑ x∈U,(mapLaw Q out).mass x)-∑ x∈U,L.mass x|≤_
  rw [hMap,hSum L]
  unfold Q
  rw [nativeConditionalFiniteLaw_event,hEq,seeded_pin_probability]
  exact seeded_reference_conditioned_graph_to_plain_pgw R roots hRoots hND T W H hr hT hW hH hHT q hq hq1
    hSub Z hZ A hA U


theorem seeded_reference_conditioned_path_law_to_plain_card
    (R : Finset V) (r : ℕ) (hR : R.card=r) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) (T W H : ℕ)
    (hr : 0<r) (hT : 2*T≤r) (hW : r≤W+2) (hH : 0<H) (hHT : H≤T)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (hSub : (r:ℝ)*q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le hq1.le) A) :
    let μ := (r:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le hq1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A)
      (by rwa [seeded_pin_probability])
    let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
    EventTVBound (mapLaw Q out).mass
      (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H).mass
      (seededReferenceProductionDebt r roots.length T W H q μ) := by
  subst r
  exact seeded_reference_conditioned_path_law_to_plain R roots hRoots hND T W H hr hT hW hH hHT q hq hq1 hSub Z hZ A hA

theorem seeded_reference_unread_extra_given_pins
    (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (i T : ℕ) (Z : Finset (Finset V)) (A : (↥Z→Bool)→Prop)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hA : 0<eventProb (bitField (E:=↥Z) q hq hq1) A) :
    let P := bitField (E:=Finset V) q hq hq1
    let Q := nativeConditionalFiniteLaw P (seededPinClause A)
      (by rwa [seeded_pin_probability])
    eventProb Q (fun x=>(seededReferenceState R roots gate x i).found.card≤T ∧
      ∃ e∈seededReferenceUnreadEdges R roots gate i x Z,x e=true)≤(T:ℝ)^2*q := by
  intro P Q
  let B (x : Finset V→Bool) :=
    (seededReferenceState R roots gate x i).found.card≤T ∧ ∃ e∈seededReferenceUnreadEdges R roots gate i x Z,x e=true
  change eventProb Q B≤_
  have hh : eventProb Q B=∑ x∈univ.filter B,Q.mass x := seeded_eventProb_filter Q B
  rw [hh]
  unfold Q
  rw [nativeConditionalFiniteLaw_event]
  have H : (fun x=>seededPinClause A x ∧ x∈univ.filter B)=(fun x=>seededPinClause A x∧B x) := by
    funext x; simp
  rw [H]
  have hP : 0<eventProb P (seededPinClause A) := by unfold P; rwa [seeded_pin_probability]
  exact (div_le_iff₀ hP).mpr (seeded_reference_unread_extra_global R roots gate i T Z A q hq hq1)

#print axioms seeded_reference_conditioned_path_law_to_plain
#print axioms seeded_reference_unread_extra_given_pins
end
end JSP960.CriticalQuery.FixedSample
