module

public import CriticalQuerySupercriticalProjectedSeparation
public import CriticalQuerySupercriticalOneRoundVariance
public import CriticalQuerySupercriticalFiniteChebyshev
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

def nativeOneRoundCanvasSelect (k d : ℕ) (F : Finset (Fin k×Fin k)) : Finset (Fin k) :=
  nativeDegreeFilterVertices (nativeCanvasPositivePairs k F) d

theorem native_one_round_canvas_edge_chart (k d : ℕ) (F : Finset (Fin k×Fin k)) :
    nativeCanvasPositivePairs k (nativePositionInducedReport k (nativeOneRoundCanvasSelect k d) F).2=
      nativeDegreeFilterEdges (nativeCanvasPositivePairs k F) d := by
  let S := nativeOneRoundCanvasSelect k d F
  change nativeCanvasPositivePairs k (F.filter (fun p=>p.1∈S ∧ p.2∈S))=
    (nativeCanvasPositivePairs k F).filter (fun e=>e⊆S)
  ext e
  unfold nativeCanvasPositivePairs
  constructor
  · intro h
    obtain ⟨hC,a,b,he,hab⟩ := mem_filter.mp h
    obtain ⟨hF,ha,hb⟩ := mem_filter.mp hab
    have hSub : e⊆S := by rw [he,insert_subset_iff,singleton_subset_iff]; exact ⟨ha,hb⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hC,a,b,he,hF⟩,hSub⟩
  · intro h
    obtain ⟨hC,hSub⟩ := mem_filter.mp h
    obtain ⟨hRoster,a,b,he,hF⟩ := mem_filter.mp hC
    have hAB : a∈S ∧ b∈S := by rwa [he,insert_subset_iff,singleton_subset_iff] at hSub
    exact mem_filter.mpr ⟨hRoster,a,b,he,mem_filter.mpr ⟨hF,hAB⟩⟩

theorem native_raw_er_sample_edges_chart (k : ℕ) (w : Finset (Fin k)→Bool) :
    nativeCanvasPositivePairs k (nativeRawERPairs k w)=
      nativeDegreeFilterSampleEdges ((univ : Finset (Fin k)).powersetCard 2) (fun e=>w e.val) := by
  rw [native_raw_er_canvas_positive_exact]
  unfold nativeDegreeFilterSampleEdges
  ext e
  constructor
  · intro h
    obtain ⟨hE,hw⟩ := mem_filter.mp h
    exact mem_map.mpr ⟨⟨e,hE⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩

set_option maxHeartbeats 2200000 in
theorem native_tf_projected_event_le_raw (k : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) (hh : q≤1/2)
    (B : Type*) [Fintype B] [DecidableEq B] (f : Finset (Fin k×Fin k)→B) (a : B→Prop) :
    eventProb (mapLaw (nativeERResidualOrdinalLaw k q hq h1) f) a≤
      eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le) (fun w=>a (f (nativeRawERPairs k w)))/
        Real.exp (-2*((k:ℝ)*q)^3) := by
  rw [native_eventProb_mapLaw_pullback]
  let P := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let S := (univ : Finset (Finset (Fin k×Fin k))).filter (fun F=>a (f F))
  have hSum : eventProb (nativeERResidualOrdinalLaw k q hq h1) (a ∘ f)=
      ∑ F∈S,(nativeERResidualOrdinalLaw k q hq h1).mass F := by
    unfold eventProb S
    rw [sum_filter]
    apply sum_congr rfl
    intro F _
    by_cases h : a (f F) <;> simp [Function.comp_apply,h]
  rw [hSum,native_er_residual_ordinal_exact_mass k q hq h1 S]
  have hN := eventProb_mono P
    (fun w=>erTriangleFree (univ : Finset (Fin k)) w ∧ nativeRawERPairs k w∈S)
    (fun w=>a (f (nativeRawERPairs k w))) (fun w hw=>(mem_filter.mp hw.2).2)
  have hZ := native_reference_triangle_veto_positive_bound k q hq.le h1 hh
  change eventProb P (fun w=>erTriangleFree (univ : Finset (Fin k)) w ∧ nativeRawERPairs k w∈S)/
      eventProb P (erTriangleFree (univ : Finset (Fin k)))≤_
  refine (div_le_div_of_nonneg_right hN ((Real.exp_pos _).le.trans hZ)).trans ?_
  refine div_le_div_of_nonneg_left ?_ (Real.exp_pos _) hZ
  unfold eventProb
  exact sum_nonneg (fun x _=>by split; exact P.nonneg _; norm_num)

#print axioms native_tf_projected_event_le_raw
end
end JSP960.CriticalQuery.FixedSample

