module

public import CriticalQuerySeededReferenceLabelled
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def seededReferenceLabelledFromFound {r : ℕ} (D : Finset (Fin r)) (x : Finset (Fin r)→Bool) :
    FiniteLaw (NativeQueryCanvas r) :=
  mapLaw (uniformlyRelabelPairs (seededOrderedOf ((D.powersetCard 2).filter (fun e=>x e=true))))
    (fun E=>some (⟨D.card,Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans_eq (by simp))⟩,E))

def seededReferencePhysicalCanvas {r : ℕ} (roots : List (Fin r)) (T W H : ℕ) (x : Finset (Fin r)→Bool) :
    FiniteLaw (NativeQueryCanvas r) :=
  let g := seededReferenceCapGate (V:=Fin r) T
  let s := seededReferenceState univ roots g x H
  let w := referenceGraphReportPath (seededReferenceCountStep univ roots g W) H 0 x
  if nativeCyclicCanonicalForestLegal r W H roots.length w then
    seededReferenceLabelledFromFound s.found x
  else dummy none

def seededReferenceCanonicalCanvas (r W H : ℕ) (seed : Finset (ℕ×ℕ)) (s : ℕ)
    (w : Path (IntegerAction W) H) : FiniteLaw (NativeQueryCanvas r) :=
  if nativeCyclicCanonicalForestLegal r W H s w then
    forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W H seed s w)
  else dummy none

theorem seeded_reference_legal_is_closed {r : ℕ} (roots : List (Fin r)) (hND : roots.Nodup) (T W H : ℕ)
    (hW : r≤W+2) (x : Finset (Fin r)→Bool) (d : Fin r) :
    let g := seededReferenceCapGate (V:=Fin r) T
    let s := seededReferenceState univ roots g x H
    let w := referenceGraphReportPath (seededReferenceCountStep univ roots g W) H 0 x
    nativeCyclicCanonicalForestLegal r W H roots.length w → s.queue=[] ∧ s.found.card≤H := by
  intro g s w hw
  have hw' : (univ : Finset (Fin r)).card≤W+2 := by simpa using hW
  let L := seededReferenceDiscovery univ roots g x H
  let D := nativePGWFrame roots.length W (referenceGraphHistory (seededReferenceCountStep univ roots g W) H x)
  have hD : forestPlantedOrdinalFromTape roots.length W H w=D := seeded_reference_frame_from_graph_tape _ _ _ _ _
  obtain ⟨hN,hF,hQueue,_⟩ := seeded_reference_discovery_invariant univ roots (subset_univ _) hND g x H
  obtain ⟨hLen,hProc,_,_⟩ := seeded_reference_ordinal_parent_decode univ roots (subset_univ _) hND T W hw' x H d
  change L.Nodup at hN
  change L.toFinset=s.found at hF
  change L.drop s.processed.card=s.queue at hQueue
  change D.known=L.length at hLen
  change D.processed=s.processed.card at hProc
  have hCard : D.known=s.found.card := by rw [hLen,←hF,List.toFinset_card_of_nodup hN]
  have hE := hw.2.1
  have hSize := hw.2.2.2
  rw [hD] at hE hSize
  rw [hProc,hLen] at hE
  refine ⟨?_,hCard ▸ hSize⟩
  rw [←hQueue,hE,List.drop_length]


#print axioms seeded_reference_legal_is_closed
end
end JSP960.CriticalQuery.FixedSample
