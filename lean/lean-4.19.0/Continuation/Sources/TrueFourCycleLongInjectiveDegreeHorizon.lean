module

public import BookPrivateCavityBFLForwardDegreeUniform
public import RemovalTerminalLawEarlyTrackingInducedHorizon
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
noncomputable section

/-- Use the true fixed-horizon degree estimate with an index-dependent
corridor and threshold, paying one finite union over actual indices. -/
theorem longInjective_degree_horizon_union (T : Finset Offer) (V : Finset ℕ)
    (stop : TrackingState→Prop) (m A : ℝ) (H : ℕ) (s : TrackingState)
    (δ B : ℕ→ℝ) (hnodup : s.graph.Nodup) (hm : 0<m)
    (hMass : 3≤m-3*(H:ℝ)) (h0 : s.index=0) (hA : 0<A)
    (hδ : ∀ j≤H,δ j∈Set.Icc 0 (1/2:ℝ))
    (hB : ∀ j≤H,0≤B j)
    (hInit : ∀ j≤H,∀ u∈V,(degree s.graph u:ℝ)+B j≤A)
    (hLog : ∀ j≤H,δ j*(Real.log m-Real.log (m-3*(j:ℝ)))≤B j/(32*A))
    (hδmono : MonotoneOn δ (Set.Iic H))
    (hgood : ∀ z, ¬stop z → z.index < H → z.graph.Nodup ∧
      (z.graph.toFinset.card:ℝ)=m-3*(z.index:ℝ) ∧
      ∃ D>0,∀ e∈z.graph,
        |((trackingWedges T z.graph e).card:ℝ)-D|≤δ z.index*D) :
    let p (i : ℕ) := (m-3*(i:ℝ))/m
    trackingHit T ∅ stop
      (fun z => z.index≤H ∧ ∃ u∈V,
        B z.index≤|(degree z.graph u:ℝ)/p z.index-(degree s.graph u:ℝ)|) H s ≤
      ∑ j∈Finset.range (H+1), 2*(V.card:ℝ)*Real.exp (-(p j)*(B j)^2/(144*A)) := by
  intro p
  let P (j : ℕ) (z : TrackingState) : Prop :=
    z.index=j ∧ ∃ u∈V, B j≤|(degree z.graph u:ℝ)/p z.index-(degree s.graph u:ℝ)|
  have hSplit (z : TrackingState) :
      (z.index≤H ∧ ∃ u∈V,
        B z.index≤|(degree z.graph u:ℝ)/p z.index-(degree s.graph u:ℝ)|) →
      ∃ j∈Finset.range (H+1), P j z := by
    intro hz
    exact ⟨z.index,mem_range.mpr (by omega : z.index<H+1),rfl,hz.2⟩
  refine (trackingHit_mono T ∅ stop _ _ hSplit H s).trans ?_
  refine (trackingHit_union (Finset.range (H+1)) T ∅ stop P H s).trans ?_
  refine sum_le_sum fun j hj => ?_
  have hjH : j≤H := by have hh := mem_range.mp hj; omega
  rw [trackingHit_accepted_cutoff T ∅ stop (P j) j (fun _ hz=>hz.1.le)
    j H s hjH (by omega)]
  have hMassJ : 3≤m-3*(j:ℝ) := by
    have hh : (j:ℝ)≤(H:ℝ) := by exact_mod_cast hjH
    linarith
  have hRealGood (z : TrackingState) (hz : ¬stop z) (hzi : z.index<j) :
      z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m-3*(z.index:ℝ) ∧
      ∃ D>0,∀ e∈z.graph,(1-δ j)*D≤((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ)≤(1+δ j)*D := by
    obtain ⟨hN,hMass,D,hD,hRows⟩ := hgood z hz (hzi.trans_le hjH)
    refine ⟨hN,hMass,D,hD,fun e he=>?_⟩
    have hrow := abs_le.mp (hRows e he)
    have hδ' := hδmono (show z.index∈Set.Iic H from hzi.le.trans hjH)
      (show j∈Set.Iic H from hjH) hzi.le
    have hmul := mul_le_mul_of_nonneg_right hδ' hD.le
    constructor <;> nlinarith only [hrow.1,hrow.2,hmul]
  have HJ := allDegrees_normalized_hit_exponential T V stop m (δ j) (B j) A j s
    hnodup hm hMassJ h0 (hδ j hjH).1 (hδ j hjH).2 (hB j hjH) hA
    (hInit j hjH) (hLog j hjH) hRealGood
  refine (trackingHit_mono T ∅ (fun z=>stop z ∨ j≤z.index) (P j)
    (fun z=>∃ u∈V, z.index≤j ∧ B j≤
      |(degree z.graph u:ℝ)/p z.index-(degree s.graph u:ℝ)|)
    (fun _ hz=>by obtain ⟨hi,u,hu,h⟩ := hz; exact ⟨u,hu,hi.le,h⟩) j s).trans ?_
  exact HJ

end
end JSP960.TrueFourCycle
