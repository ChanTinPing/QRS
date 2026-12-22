module

public import CriticalQueryMarkedRateAccounting
public import CriticalQueryTrueResidualForestNativeCorePlantedOccupation
@[expose] public section
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable FixedSample
open scoped Classical
noncomputable section

theorem forest_single_bucket (m : ℕ) :
    bucketSize (fun _ : Fin m => (none : Option Empty)) none=m := by
  simpa [Fintype.sum_option] using! bucketSize_sum (fun _ : Fin m => (none : Option Empty))

theorem forest_planted_count_hellinger {V : Type*} [DecidableEq V] (U : Finset V) (k : ℕ)
    (xs : List V) (hn : xs.Nodup) (hu : ∀ x∈xs,x∈U) (hm : xs.length<U.card) (hk : k+1<U.card)
    (W : ℕ) (μ h : ℝ) (hμ : 0≤μ) (h0 : 0<h)
    (hMean : h≤(xs.length:ℝ)*(((k:ℝ)+1)/U.card)) (hμh : h≤μ) :
    let q : ℝ := ((k:ℝ)+1)/U.card
    let c := fun _ : Fin xs.length => (none : Option Empty)
    let b := fun _ : Option Empty => μ
    hsq (mapLaw (bitsLaw U (k+1) xs hk.le) (markedEval c W)) (poiColors b (fun _=>hμ) W)≤
      8*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+4*xs.length*q^2+
        ((xs.length:ℝ)*q-μ)^2/(2*h) := by
  dsimp only
  have H := real_marked_batch_ideal U k xs hn hu hm hk
    (fun _ : Fin xs.length => (none : Option Empty)) W
    (fun _ : Option Empty => μ) (fun _=>hμ) h h0
    (by rw [forest_single_bucket]; exact hMean) hμh
  dsimp only at H
  simp only [forest_single_bucket,Fintype.sum_empty,add_zero] at H
  refine H.trans_eq ?_
  ring

#print axioms forest_planted_count_hellinger
end
end JSP960.CriticalQuery.Poissonization
