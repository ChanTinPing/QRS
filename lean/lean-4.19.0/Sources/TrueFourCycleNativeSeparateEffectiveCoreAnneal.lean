module

public import TrueFourCycleNativeInitialMarkedCodeDecode
@[expose] public section

/-! Different declared physical cores may live on different
scoped effective master clock spaces. Annealing their summed
marked errors uses only the fixed-core marginal and actual
prefix spread; it does not posit a common joint law across
counterfactual effective cores. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open MeasureTheory Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 4900000 in
theorem separate_declared_cores_marked_anneal
    {H J W : Type*} [Fintype J] [DecidableEq W]
    (I : J→Type*) [∀ j,Fintype (I j)]
    (X : J→H→Type*) [∀ j h,MeasurableSpace (X j h)]
    (P : OutcomeLaw H)
    (μ : (j : J)→(h : H)→Measure (X j h)) (hμ : ∀ j h,IsFiniteMeasure (μ j h))
    (event : (j : J)→I j→(h : H)→Set (X j h))
    (ok : J→H→Bool) (roster : J→H→Finset W)
    (mark : (j : J)→H→W→Option (I j))
    (cover : (j : J)→(h : H)→W→Set (X j h))
    (Q price : J→ℝ) (hPrice : ∀ j,0≤price j)
    (hCount : ∀ j h,h∈P.outcomes → ((roster j h).card:ℝ)≤Q j)
    (hCover : ∀ j i h,h∈P.outcomes → ∀ x∈event j i h,∃ w,
      w∈roster j h ∧ mark j h w=some i ∧ x∈cover j h w)
    (hOk : ∀ j h w,∀ x∈cover j h w,ok j h=true)
    (hPay : ∀ j h,h∈P.outcomes → ok j h=true →
      ∀ w∈roster j h,(μ j h (cover j h w)).toReal≤price j) :
    (∑ j,∑ i,mixedClockMass P (μ j) (event j i))≤∑ j,prob P (ok j)*(Q j*price j) := by
  classical
  apply Finset.sum_le_sum
  intro j _
  have hOne := initial_host_only_marked_roster_anneal
    P (μ j) (hμ j) (event j) (fun _ : Unit=>ok j)
    (fun _ : Unit=>roster j) (fun _ : Unit=>cover j) (fun _ : Unit=>mark j)
    (fun _ : Unit=>Q j) (fun _ : Unit=>price j)
    (fun _=>hPrice j) (fun _=>hCount j)
    (fun i h hh x hx=>by
      obtain ⟨w,hw,hM,hp⟩ := hCover j i h hh x hx
      exact ⟨(),w,hw,hM,hp⟩)
    (fun _=>hOk j) (fun _=>hPay j)
  simpa using hOne

end
end JSP960.TrueFourCycle

