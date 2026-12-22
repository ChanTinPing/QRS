module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCurvatureAbs
public import BookPrivateCavitySameMStaticTrueDegreeGateCurvatureWitness
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology Interval
noncomputable section

theorem degree_gate_guarded_mean_tendsto_pointwise (T : Finset Offer) (good : ℕ → Graph → Prop)
    (F : ℕ → Graph → ℝ) (L : Graph → ℝ)
    (h : ∀ G,Tendsto (fun d=>F d G) atTop (𝓝 (L G))) (n i : ℕ) (G : Graph) :
    Tendsto (fun d=>guardedHostMean T good (F d) n i G) atTop (𝓝 (guardedHostMean T good L n i G)) := by
  induction n generalizing i G with
  | zero =>
    by_cases hG : good i G
    · simpa [guardedHostMean,hG] using h G
    · simp [guardedHostMean,hG]
  | succ n ih =>
    by_cases hG : good i G
    · simp only [guardedHostMean,hG,ite_true]
      exact (tendsto_finsetSum _ (fun t _=>ih (i+1) (removeOffer G t))).div_const _
    · simp [guardedHostMean,hG]

theorem degree_gate_native_root_curv_limit_exists (N : ℕ) (G : Graph) (e : Edge) (t base : Offer)
    (hOrder : e.1≤e.2) :
    ∃ K : ℝ→ℝ, TendstoUniformlyOn
      (fun d=>degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none 1 t)
      K atTop (Set.Icc (0:ℝ) 1) := by
  let S := degreeGateCoverStart e.1 e.2 base
  let T := liveProposals (physicalCompleteOffers N) G
  have hTyped : degreeGateTyped S T := by simp [S,degreeGateTyped,degreeGateCoverStart]
  have hSize : S.roster.card≤S.graph.length := by simp [S,degreeGateCoverStart]
  have hR : (0,1)∈S.graph := (degree_gate_tree_start _ _ _).root_mem
  obtain ⟨_,_,K,_,_,hK,_⟩ := degree_gate_sync_uniform_derivative_limits clockMeasure S T hTyped hSize
    (0,1) hR (fun _=>true) t
  have he : canonicalEdge e.1 e.2=e := Prod.ext (min_eq_left hOrder) (max_eq_right hOrder)
  refine ⟨K,?_⟩
  apply hK.congr
  exact Eventually.of_forall (fun d a ha=>by
    simpa [S,he] using (degree_gate_direct_curv_eq_physical e.1 e.2 base T d t ha).symm)

def degreeGateNativeRootCurvLimit (N : ℕ) (G : Graph) (e : Edge) (t base : Offer) (a : ℝ) : ℝ :=
  if h : e.1≤e.2 then (degree_gate_native_root_curv_limit_exists N G e t base h).choose a else 0

theorem degree_gate_native_root_curv_limit (N : ℕ) (G : Graph) (e : Edge) (t base : Offer)
    (hOrder : e.1≤e.2) :
    TendstoUniformlyOn
      (fun d=>degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none 1 t)
      (degreeGateNativeRootCurvLimit N G e t base) atTop (Set.Icc (0:ℝ) 1) := by
  have hL : degreeGateNativeRootCurvLimit N G e t base =
      (degree_gate_native_root_curv_limit_exists N G e t base hOrder).choose := by
    funext a
    simp only [degreeGateNativeRootCurvLimit,dite_eq_left hOrder]
  rw [hL]
  exact (degree_gate_native_root_curv_limit_exists N G e t base hOrder).choose_spec

def degreeGatePhysicalCurvLimitAbs (N : ℕ) (G : Graph) (base : Offer) (a : ℝ) : ℝ :=
  ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
  ∑ t∈liveProposals (physicalCompleteOffers N) G,
    |degreeGateNativeRootCurvLimit N G e t base a|

theorem degree_gate_physical_curv_limit_abs_tendsto (N : ℕ) (G : Graph) (base : Offer) (a : ℝ)
    (ha : a∈Set.Icc 0 1) :
    Tendsto (fun d=>degreeGatePhysicalNativeCurvAbs N d G 1 a) atTop
      (𝓝 (degreeGatePhysicalCurvLimitAbs N G base a)) := by
  apply tendsto_finsetSum
  intro e he
  have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)
  apply tendsto_finsetSum
  intro t _
  exact ((degree_gate_native_root_curv_limit N G e t base hE.1.le).tendsto_at ha).abs

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
