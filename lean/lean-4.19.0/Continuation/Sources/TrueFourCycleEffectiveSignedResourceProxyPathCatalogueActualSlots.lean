module

public import TrueFourCycleEffectiveSignedResourceProxyPathSlotIncidenceTranspose
public import TrueFourCycleRawProxyNativeSourceSlots
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators
noncomputable section

def effectiveProxyPhysicalSlotIndex (g : Graph) (T : Finset Offer)
    (hw : ∀ j∈T,Eligible g j) (e : CutEdge g) (q : CutFace T) : Fin 3 :=
  if h : ∃ i : Fin 3,rawProxyPhysicalIncidence g T hw q i=e then h.choose else 0

theorem effective_proxy_slot_index_actual_incidence (g : Graph) (T : Finset Offer)
    (hw : ∀ j∈T,Eligible g j) (q : CutFace T) (i : Fin 3) :
    effectiveProxyPhysicalSlotIndex g T hw (rawProxyPhysicalIncidence g T hw q i) q=i := by
  unfold effectiveProxyPhysicalSlotIndex
  have H : ∃ k : Fin 3,rawProxyPhysicalIncidence g T hw q k=
      rawProxyPhysicalIncidence g T hw q i := ⟨i,rfl⟩
  rw [dite_eq_left H]
  exact raw_proxy_physical_incidence_injective g T hw q H.choose_spec

/-- Literal external effective active/neutral scalar when indexed by
an actual (resource, candidate) of the proxy field. The finite root
role is uniquely recovered on each true incidence. -/
def effectiveProxyLiteralCatalogueSources
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
  let g := host (physicalCompleteGraph n) h
  let T := liveProposals (physicalCompleteOffers n) g
  let hw : ∀ j∈T,Eligible g j := fun _ hq=>(mem_filter.mp hq).2
  ((fun (t s : ℝ) (e : CutEdge g) (q : CutFace T)=>
      rawProxyNativeΨ n q.val (effectiveProxyPhysicalSlotIndex g T hw e q) h t s),
    (fun (s : ℝ) (e : CutEdge g) (q : CutFace T)=>
      rawProxyNativeC n q.val (effectiveProxyPhysicalSlotIndex g T hw e q) h s))

theorem effective_proxy_literal_sources_at_slot
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (t s : ℝ) :
    let g := host (physicalCompleteGraph n) h
    let T := liveProposals (physicalCompleteOffers n) g
    let hw : ∀ j∈T,Eligible g j := fun _ hq=>(mem_filter.mp hq).2
    let Ξ := effectiveProxyLiteralCatalogueSources n h
    ∀ (q : CutFace T) (i : Fin 3),
      Ξ.1 t s (rawProxyPhysicalIncidence g T hw q i) q=rawProxyNativeΨ n q.val i h t s ∧
      Ξ.2 s (rawProxyPhysicalIncidence g T hw q i) q=rawProxyNativeC n q.val i h s := by
  intro g T hw Ξ q i
  constructor
  · change rawProxyNativeΨ n q.val (effectiveProxyPhysicalSlotIndex g T hw
      (rawProxyPhysicalIncidence g T hw q i) q) h t s=_
    rw [effective_proxy_slot_index_actual_incidence]
  · change rawProxyNativeC n q.val (effectiveProxyPhysicalSlotIndex g T hw
      (rawProxyPhysicalIncidence g T hw q i) q) h s=_
    rw [effective_proxy_slot_index_actual_incidence]

#print axioms effective_proxy_literal_sources_at_slot
end
end JSP960.TrueFourCycle
