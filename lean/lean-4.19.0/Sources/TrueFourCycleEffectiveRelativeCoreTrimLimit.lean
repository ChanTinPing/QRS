module

public import TrueFourCycleEffectiveRelativeCoreTrimChart
public import TrueFourCycleEffectiveRelativeCoreReindex
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1400000 in
theorem effective_core_trim_limit_exact (g : Graph) (T B : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) :
    let T' := T.filter (fun a=>a∉B)
    let hw' : ∀ q∈T',Eligible g q := fun q hq=>hw q (Finset.mem_filter.mp hq).1
    let C := physicalCatalog g T hw
    let D := effectiveDirectedCoreCatalogue C (fun _=>True) (fun a=>a.val∉B)
    let E := physicalCatalog g T' hw'
    let f := effectiveCoreTrimInclusion T B
    ∀ (M : C(ClockWindow,(CutEdge g×CutFace T')→ℝ))
      (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ)),
      Tendsto E.depthMap atTop (𝓝 M) → Tendsto D.depthMap atTop (𝓝 K) →
      ∀ (t : ClockWindow) (e : CutEdge g),
      E.survive (extendMap M) e t=D.survive (extendMap K) e t ∧
      ∀ a,E.omit (extendMap M) e a t = D.omit (extendMap K) e (f a) t := by
  intro T' hw' C D E f M K hM hK t e
  obtain ⟨hRows,hL,hR⟩ := effective_core_trim_chart g T B hw
  have hHits (b : CutEdge g) (a : CutFace T') (s : ClockWindow) : extendMap M b a s=extendMap K b (f a) s := by
    apply tendsto_nhds_unique (extendMap_is_limit E M hM b a s)
    have H := extendMap_is_limit D K hK b (f a) s
    exact H.congr' (Eventually.of_forall fun n=>
      (effective_core_reindex_depth_hit D E f hRows hL hR n b a s).symm)
  have hWhole (b : CutEdge g) (a : CutFace T') (s : ℝ) :
      extendMap M b a s=extendMap K b (f a) s := by
    have H := hHits b a (clipTime s)
    simpa only [extendMap,clipTime_of_mem (clipTime s).2] using H
  refine ⟨?_,fun a=>?_⟩
  · exact effective_core_reindex_survival D E f hRows _ _ hWhole e t
  · exact effective_core_reindex_omitted_product D E f hRows _ _ hWhole e a t

#print axioms effective_core_trim_limit_exact
end
end JSP960.TrueFourCycle
