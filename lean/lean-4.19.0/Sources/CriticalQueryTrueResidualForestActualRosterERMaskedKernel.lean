module

public import CriticalQueryTrueResidualForestActualAcyclicERLaw
public import CriticalQueryTrueResidualForestActualRosterERMask
public import CriticalQueryTrueResidualForestActualCanonicalRelabelLaw
public import CriticalQueryActualLateNativeCyclicForestRefinement
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section


def forestRosterMaskOrderEquivFor (r : ℕ) (C : NativeLabelledCycleBlock r)
    (U : Finset (Fin r)) (hU : ∀ i,i∈U↔i∉C.1) : ↥U ≃o nativeForestPositions r C where
  toEquiv := {
    toFun := fun x=>⟨x.val,(hU _).mp x.property⟩
    invFun := fun x=>⟨x.val,(hU _).mpr x.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  map_rel_iff' := Iff.rfl

def forestRosterMaskTransportFor (r : ℕ) (C : NativeLabelledCycleBlock r)
    (U : Finset (Fin r)) (hU : ∀ i,i∈U↔i∉C.1) (s : Finset (↥U×↥U)) :
    Finset (nativeForestPositions r C×nativeForestPositions r C) :=
  let e := (forestRosterMaskOrderEquivFor r C U hU).toEquiv
  s.map (e.prodCongr e).toEmbedding

theorem forest_roster_mask_transport_read_for (r : ℕ) (C : NativeLabelledCycleBlock r)
    (U : Finset (Fin r)) (hU : ∀ i,i∈U↔i∉C.1) (x : Finset (Fin r)→Bool) :
    forestRosterMaskTransportFor r C U hU (forestRosterDirected U (fun e=>x e.val)) =
      nativeMaskedForestRead r C
        (literalInducedPairs (referenceRosterGraph (univ : Finset (Fin r)) x) univ) := by
  ext ⟨a,b⟩
  have ha : a.val∈U := (hU _).mpr a.property
  have hb : b.val∈U := (hU _).mpr b.property
  by_cases hab : a.val=b.val
  · simp [forestRosterMaskTransportFor,forestRosterMaskOrderEquivFor,forestRosterDirected,forestRosterBitGraph,
      nativeMaskedForestRead,literalInducedPairs,referenceRosterGraph,nativeExtendRosterEdgeBits,hab]
  · have he : ({a.val,b.val}:Finset (Fin r))∈U.powersetCard 2 :=
      mem_powersetCard.mpr ⟨by simp [insert_subset,ha,hb],by simp [hab]⟩
    simp [forestRosterMaskTransportFor,forestRosterMaskOrderEquivFor,forestRosterDirected,forestRosterBitGraph,
      nativeMaskedForestRead,literalInducedPairs,referenceRosterGraph,nativeExtendRosterEdgeBits,ha,hb,hab,he,
      a.property,b.property,insert_subset]
    congr 1
    ext u
    simp


set_option maxHeartbeats 1100000 in
theorem native_reference_masked_canonical_event
    (r : ℕ) (C : NativeLabelledCycleBlock r) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (U : Finset (Fin r)) (hU : ∀ i,i∈U↔i∉C.1)
    (B : Finset (nativeForestPositions r C×nativeForestPositions r C)→Prop) :
    let B' := fun s=>B (forestRosterMaskTransportFor r C U hU s)
    (∑ s : CanonicalForestState ↥U, if B' (forestCanonicalDirected s)
      then (forestCanonicalLaw ↥U q hq h1).mass s else 0) =
      eventProb (nativeAcyclicERForestLaw r C q hq h1) B := by
  intro B'
  let e := forestRosterMaskOrderEquivFor r C U hU
  unfold nativeAcyclicERForestLaw
  rw [native_eventProb_mapLaw_pullback]
  unfold eventProb
  rw [←(forestCanonicalStateEquiv e).sum_comp]
  apply sum_congr rfl
  intro s _
  have h := forest_canonical_directed_equiv e s
  change forestCanonicalDirected (forestCanonicalStateEquiv e s) =
    forestRosterMaskTransportFor r C U hU (forestCanonicalDirected s) at h
  have hm := forest_canonical_law_equiv_mass e q hq h1 s
  change (if B' (forestCanonicalDirected s) then (forestCanonicalLaw ↥U q hq h1).mass s else 0)=_
  by_cases hB : B' (forestCanonicalDirected s)
  · have hB' : (B ∘ forestCanonicalDirected) (forestCanonicalStateEquiv e s) := by
      change B (forestCanonicalDirected (forestCanonicalStateEquiv e s))
      rwa [h]
    rw [if_pos hB,if_pos hB']
    exact hm.symm
  · have hB' : ¬ (B ∘ forestCanonicalDirected) (forestCanonicalStateEquiv e s) := by
      change ¬ B (forestCanonicalDirected (forestCanonicalStateEquiv e s))
      rwa [h]
    simp only [if_neg hB,if_neg hB']

def nativeAcyclicERMaskedRead (r : ℕ) (C : NativeLabelledCycleBlock r)
    (x : Finset (Fin r)→Bool) : Finset (nativeForestPositions r C×nativeForestPositions r C) :=
  nativeMaskedForestRead r C (literalInducedPairs (referenceRosterGraph (univ : Finset (Fin r)) x) univ)

set_option maxHeartbeats 1800000 in
theorem native_reference_closed_acyclic_masked_kernel
    (r : ℕ) (C : NativeLabelledCycleBlock r) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (Z : ({e : Finset (Fin r) // e∉nativeCoreHoleEdges univ C.1}→Bool)→Prop)
    (B : Finset (nativeForestPositions r C×nativeForestPositions r C)→Prop)
    (hClosed : ∀ x : Finset (Fin r)→Bool,Z (fun e=>x e.val)→
      ∀ a∈C.1,∀ b∈univ\C.1,x {a,b}=false)
    (hHead : ∀ x : Finset (Fin r)→Bool,Z (fun e=>x e.val)→erTriangleFree (univ∩C.1) x)
    (hZ : 0<eventProb (bitField (E:={e : Finset (Fin r) // e∉nativeCoreHoleEdges univ C.1})
      q hq.le h1.le) Z) :
    let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
    let A := fun y=>(forestRosterBitGraph (univ\C.1) y).IsAcyclic
    let M := nativeAcyclicERMaskedRead r C
    eventProb P (fun x=>Z (fun e=>x e.val)∧erTriangleFree univ x∧
      A (fun e=>x e.val)∧B (M x)) /
      eventProb P (fun x=>Z (fun e=>x e.val)∧erTriangleFree univ x∧A (fun e=>x e.val)) =
    nativeAcyclicERForestEvent r C q hq h1 B := by
  have hI : instDecidableEqFin r=(@LinearOrder.toDecidableEq (Fin r) inferInstance) := Subsingleton.elim _ _
  revert Z B hClosed hHead hZ
  rw [hI]
  intro Z B hClosed hHead hZ
  letI : DecidableEq (Fin r) := @LinearOrder.toDecidableEq (Fin r) inferInstance
  classical
  dsimp only
  let U := (univ : Finset (Fin r))\C.1
  have hU : ∀ i,i∈U↔i∉C.1 := by intro i; simp [U]
  let B' := fun s=>B (forestRosterMaskTransportFor r C U hU s)
  have hE : ∀ x : Finset (Fin r)→Bool,
      B (nativeAcyclicERMaskedRead r C x) =
        B' (forestRosterDirected U (fun f=>x f.val)) := fun x=>
    congrArg B (forest_roster_mask_transport_read_for r C U hU x).symm
  let A := fun y=>(forestRosterBitGraph U y).IsAcyclic
  let N := fun x : Finset (Fin r)→Bool=> Z (fun e=>x e.val)∧erTriangleFree univ x∧
    A (fun e=>x e.val)∧B (nativeAcyclicERMaskedRead r C x)
  let N' := fun x : Finset (Fin r)→Bool=>Z (fun e=>x e.val)∧erTriangleFree univ x∧
    A (fun e=>x e.val)∧B' (forestRosterDirected U (fun e=>x e.val))
  let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
  have hNN : N=N' := by
    funext x
    exact congrArg (fun L : Prop=>Z (fun e=>x e.val)∧erTriangleFree univ x∧
      A (fun e=>x e.val)∧L) (hE x)
  change eventProb P N/eventProb P _=_
  rw [hNN]
  refine Eq.trans ?_ (native_reference_masked_canonical_event r C q hq h1 U hU B)
  have hh := forest_roster_reference_acyclic_from_closed (univ : Finset (Fin r)) C.1 q hq h1 Z B'
    hClosed hHead hZ
  exact hh

#print axioms native_reference_closed_acyclic_masked_kernel
end
end JSP960.CriticalQuery.Predictable
