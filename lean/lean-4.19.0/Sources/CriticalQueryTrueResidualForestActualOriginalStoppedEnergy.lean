module

public import CriticalQueryTrueResidualForestActualOriginalStoppedOnce
public import CriticalQueryTrueResidualForestActualOriginalDensitySource
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 2500000 in
theorem forest_original_density_energy_once_at_native_stop
    (G : SimpleGraph X) [DecidableRel G.Adj] (r W K₀ N D B K : ℕ)
    (hr : r<(univ : Finset X).card)
    (hN₀ : N≤r) (x₀ : X) (hCap : ∀ x,(hostHits G x (univ : Finset X)).card≤W+2)
    (hDeg : ∀ x,(univ.filter (G.Adj x)).card≤D)
    (hB : ∀ x y,x≠y → (univ.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B)
    (hSmall : 2*(2*D+2)≤(univ : Finset X).card-r)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (R p d E β h U : ℝ)
    (hR : 4≤R) (hN : (Fintype.card X:ℝ)=R^2) (hrU : (r:ℝ)≤2*R) (hDU : (D:ℝ)≤2*R)
    (hpL : 1/(2*R)≤p) (hpU : p≤2/R) (hd : d=p*(Fintype.card X:ℝ)) (hdU : d≤2*R)
    (hE : 0≤E) (hEU : E≤R) (hβ : 0≤β) (hh : R^2/8≤h)
    (hMass : ∑ x,∑ y,forestAdjMatrix G x y=(Fintype.card X:ℝ)*d)
    (hU : ∑ x,((∑ y,forestAdjMatrix G x y)-d)^2≤U)
    (hRows : sliceMean univ r (fun S=>if ForestGoodHoleRows G univ S p E then 0 else 1)≤β)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→Prop) :
    let T := initCanonical univ r hr.le
    let Q := fun S=>forestOriginalSliceDensityError G univ S D K p E h
    (∑ j∈range (N+1),pathMean (orderedTrueTape G W j T)
      (fun w=>if firstLateEmpty K₀ j (mapPath Prod.fst j w)=some j ∧ guard j w then
        let F := orderedForwardCursor G W j T w
        pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
          (fun S=>R*(Q (F.state.processed∪S))^2) else 0))≤
      10^13*(((E+4)/R)^2+β+((B:ℝ)+1)^2/R+U^2/R^7+(1+(K:ℝ))^2/R) := by
  let f := fun S=>R*(forestOriginalSliceDensityError G univ S D K p E h)^2
  have hR0 : 0≤R := by linarith only [hR]
  have hs := native_stop_original_uniform_guard_once G r W K₀ N hr.le hN₀ x₀ hCap guard f
    (fun S=>mul_nonneg hR0 (sq_nonneg _))
  apply hs.trans
  unfold f
  rw [sliceMean_smul]
  apply forest_original_density_physical_source_energy G univ r D B K hr
    (fun x _=>hDeg x) (fun x _ y _=>hB x y) hSmall hStar R p d E β h U
    hR (by simpa only [card_univ] using hN) hrU hDU hpL hpU
    (by simpa only [card_univ] using hd) hdU hE hEU hβ hh
    (by simpa only [card_univ] using hMass) hU hRows

#print axioms forest_original_density_energy_once_at_native_stop
end
end JSP960.CriticalQuery.FixedSample
