module

public import CriticalQuerySeededReferenceCount
public import CriticalQueryTrueResidualForestNativeCorePlantedVisible
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem seeded_reference_count_hsq (m W : ℕ) (q μ h : ℝ) (hq : 0<q) (hq1 : q<1)
    (hμ : 0≤μ) (h0 : 0<h) (hm : h≤(m:ℝ)*q) (hμh : h≤μ) :
    hsq (iidPhysicalOffspring q hq.le hq1.le m W) (forestPlantedCountReference W μ hμ) ≤
      2*(m:ℝ)*q^2+(((m:ℝ)*q-μ)^2)/(2*h) := by
  let c := uncoloredCountTag m
  let P := mapLaw (iid q hq.le hq1.le m) (markedEval c W)
  let a := fun _ : Option Empty=>(m:ℝ)*q
  let b := fun _ : Option Empty=>μ
  let Q := poiColors a (fun _=>by dsimp [a]; positivity) W
  let L := poiColors b (fun _=>hμ) W
  have hP : mapLaw P (decodeUncoloredCount W)=iidPhysicalOffspring q hq.le hq1.le m W := by
    unfold P iidPhysicalOffspring
    rw [map_comp_law]
    congr 1
    exact funext (physical_uncolored_bit_count W m)
  have hPQ : hsq P Q≤(m:ℝ)*q^2 := by
    unfold P
    rw [independent_markedEval]
    simpa only [c,uncolored_count_bucket,Q,a,Fintype.sum_option,Fintype.sum_empty,add_zero] using
      colored_poissonization_hsq (bucketSize c) q hq hq1 W
  have hQL : hsq Q L≤(((m:ℝ)*q-μ)^2)/(4*h) := by
    simpa only [Q,L,a,b,Fintype.sum_empty,add_zero] using
      poisson_bins_rate_error a b (fun _=>by dsimp [a]; positivity) (fun _=>hμ) h h0 hm hμh W
  have he : 2*((↑m*q-μ)^2/(4*h)) = ((↑m*q-μ)^2)/(2*h) := by field_simp [h0.ne']; ring
  rw [←hP]
  change hsq (mapLaw P _) (mapLaw L _)≤_
  refine (hsq_mapLaw P L _).trans ((hsq_triangle_sq P Q L).trans ?_)
  linarith only [hPQ,hQL,he]

#print axioms seeded_reference_count_hsq
end
end JSP960.CriticalQuery.FixedSample
