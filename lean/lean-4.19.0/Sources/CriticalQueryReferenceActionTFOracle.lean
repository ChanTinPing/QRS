module

public import CriticalQueryReferenceActionReportTF
public import CriticalQueryReferenceActionMean
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- The actual TF-conditioned reference coarse tape and the shared
count-and-rank-bin oracle, on the same optional visible stopping rule.
The veto and Hellinger bills are added rather than reconditioning
an intermediate oracle tape. -/
theorem referenceAction_tf_latched_path_tv
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W K : ℕ)
    (hB : 0<B) (hBW : W≤(J+1)*B)
    (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card ∧ s.2-s.1≤K)
    (q : ℝ) (hp : 0<q) (hq : q<1)
    (hBudget : (R.card:ℝ)*q*W+(K:ℝ)+W≤R.card) (n : ℕ) :
    let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := referenceGraphReportPath (referenceActionOut R G W (referenceRankBin J B)) n 0
    let c := (1-q^3)^R.card.choose 3
    let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
    let d := q^3*((n:ℝ)*(1+R.card*q))*(R.card.choose 2:ℝ)
    E+d<c →
    EventTVBound
      (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R))))
      (pathLaw (referenceLatchedIdeal R.card W J B q g) [] n).mass
      (d/(c-E)+(E+d)/(c-(E+d))+√((n:ℝ)*referenceActionBill R.card K W q)) := by
  classical
  dsimp only
  let G := g ∘ (referenceActionCoordinates : RefFIFOState V→ℕ×ℕ)
  let p := bitField (E:=Finset V) q hp.le hq.le
  let T := referenceGraphReportPath (referenceActionOut R G W (referenceRankBin J B)) n 0
  let c := (1-q^3)^R.card.choose 3
  let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let d := q^3*((n:ℝ)*(1+R.card*q))*(R.card.choose 2:ℝ)
  let δ := q^3*mean p (fun x=>((referenceActionState R G x n).found.card:ℝ))*(R.card.choose 2:ℝ)
  change E+d<c → EventTVBound (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R))))
    (pathLaw (referenceLatchedIdeal R.card W J B q g) [] n).mass
    (d/(c-E)+(E+d)/(c-(E+d))+√((n:ℝ)*referenceActionBill R.card K W q))
  intro h
  have hd : 0≤d := by unfold d; positivity
  have hδ : δ≤d := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (referenceAction_mean_discovered_le R G q hp hq n) (pow_nonneg hp.le _))
      (Nat.cast_nonneg _)
  have hSmall : E+δ<c := by linarith only [h,hδ]
  have hV := referenceAction_report_veto_tv R G W n (referenceRankBin J B) q hp hq hSmall
  change EventTVBound (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R))))
    (pushMass T p.mass) (δ/(c-E)+(E+δ)/(c-(E+δ))) at hV
  have hV' : EventTVBound (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R))))
    (pushMass T p.mass) (d/(c-E)+(E+d)/(c-(E+d))) := by
    intro S
    apply (hV S).trans
    apply add_le_add (div_le_div_of_nonneg_right hδ (by linarith only [h,hd]))
    have hED : 0≤E+d := add_nonneg (by unfold E; positivity) hd
    exact (div_le_div_of_nonneg_right (by linarith only [hδ]) (by linarith only [hSmall])).trans
      (div_le_div_of_nonneg_left hED (by linarith only [h]) (by linarith only [hδ]))
  have hR := referenceAction_latched_path_tv R g J B W K hB hBW hg q hp hq hBudget n
  change EventTVBound (pushMass T p.mass) _ _ at hR
  exact eventTVBound_triangle hV' hR

end
end JSP960.CriticalQuery.Reference
