module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalLinkEquiv
public import TrueFourCycleEffectivePhysicalAnchorNativePower
public import TrueFourCycleEffectivePhysicalStarCompression
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

/-- Actual residual fixed power on the same frozen root link.
Its smallness is separate from the stripe needed for the linear
row defect in the relative first-mixed-entry telescope. -/
theorem off_long_root_actual_residual_power
    {a : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,t4ActualGood N a i G →
      ∀ (x : GraphVertex G) (K : ℕ) (u v : effectivePhysicalSpoke G x),
        let h := wheelCutDensity N (lowerCommonM₀ N) i
        let E := effectivePhysicalLink G x h-flatLinkMatrix
        |(E^K) u v|≤((N:ℝ)^(-a)+(N:ℝ)^(-(a/(8*((2^(37:ℕ):ℕ):ℝ)))))^K := by
  filter_upwards [effective_native_anchor_power_of_strong_prefix ha haε] with N hSpec
  intro i hi G hg x K u v h E
  let T := liveProposals (physicalCompleteOffers N) G
  let hT : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
  have hGeo := complete_accepted_geometry hg.1.1.2.1
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 :=
    (hGeo.2.2 e (List.mem_toFinset.mp he)).1
  have hBounds (e : Edge) (he : e∈G.toFinset) : e.2<N :=
    (hGeo.2.2 e (List.mem_toFinset.mp he)).2
  have hPool : ∀ t,Eligible G t→t∈T :=
    degree_gate_complete_pool_of_geometry N G (fun e he=>hBounds e (List.mem_toFinset.mpr he))
  let q := (N:ℝ)^(-a)+(N:ℝ)^(-(a/(8*((2^(37:ℕ):ℕ):ℝ))))
  have hq : 0≤q := by unfold q; positivity
  have hVec (w : effectivePhysicalSpoke G x→ℝ) :
      vectorTwoNorm (E *ᵥ w)≤q*vectorTwoNorm w :=
    (effective_physical_star_discrepancy G T hT hPool hSort h x w).trans
      (mul_le_mul_of_nonneg_right (hSpec i hi G hg x) (by unfold vectorTwoNorm; positivity))
  have hWord := contracted_residual_product_entry (fun _ : Unit=>E) hq
    (fun _ w=>hVec w) (List.replicate K ()) u v
  simpa only [List.map_replicate,List.prod_replicate,List.length_replicate,q] using hWord

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
