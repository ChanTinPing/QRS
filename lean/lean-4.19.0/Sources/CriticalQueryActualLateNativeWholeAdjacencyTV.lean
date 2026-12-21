module

public import CriticalQueryActualLateNativeReferenceCompletionTV
public import CriticalQueryActualLateNativeClosedComponents
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference FIFO
noncomputable section
variable {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]

theorem native_mapLaw_id {X : Type*} [Fintype X] [DecidableEq X] (P : FiniteLaw X) : mapLaw P id=P := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  rfl

theorem native_reference_commute_card_cast {W K r s : ℕ} (h : r=s)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (A : FiniteLaw (CriticalExactPrefixTape W K r)) (j : ℕ) :
    mapLaw (applyFiniteRandomKernel A (nativeFillClosedGraph r q hq h1 ∘ nativeVisibleClosedGraph W j K r))
      (fun E=>E.image (Prod.map (finCongr h) (finCongr h)))=
    applyFiniteRandomKernel (mapLaw A (criticalExactPrefixCast W K h))
      (nativeFillClosedGraph s q hq h1 ∘ nativeVisibleClosedGraph W j K s) := by
  subst s
  have h₀ : (fun E : Finset (Fin r×Fin r)=>E.image (Prod.map (finCongr (rfl : r=r)) (finCongr (rfl : r=r))))=id := by
    funext E
    have h : Prod.map (finCongr (rfl : r=r)) (finCongr (rfl : r=r))=id := by
      funext z; cases z; rfl
    rw [h,image_id]
    rfl
  have h₁ : criticalExactPrefixCast W K (rfl : r=r)=id := by funext z; rfl
  rw [h₀,h₁]
  simp only [native_mapLaw_id]

theorem native_probability_event_le_of_eventTV {X : Type*} [Fintype X]
    (P Q : FiniteLaw X) (ε : ℝ) (h : EventTVBound P.mass Q.mass ε) (A : X→Prop) :
    probability Q A≤probability P A+ε := by
  classical
  have hp := h (univ.filter A)
  rw [late_probability_eq_eventmass Q A,late_probability_eq_eventmass P A]
  unfold eventMass
  linarith only [(abs_le.mp hp).1]

set_option maxHeartbeats 2900000 in
theorem native_actual_critical_whole_labelled_tv_given_hole_average
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (R : Finset Z) (W r K n : ℕ) (hr : r≤(univ : Finset V).card) (hn : n≤r) (d : V) (dR : Z)
    (hR : R.card=r) (hWR : r≤W+2)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (ε ζ : ℝ) (hε : 0≤ε)
    (hHole : nativeActualStopHoleTV G (initCanonical univ r hr) W K n d q hq h1≤ε) :
    let T := initCanonical (univ : Finset V) r hr
    let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) n []
    let P := mapLaw (orderedTrueTape G W n T) m
    let marker := fun x=>(refMacroCountPath R W n x,refMacroExactMarkPath R W n dR x)
    let Q₀ := mapLaw (criticalReferenceTFLaw R q hq h1) marker
    let Q := mapLaw Q₀ (criticalExactPrefixCast W n hR)
    EventTVBound P.mass Q.mass ζ →
    EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
      (mapLaw (nativeReferenceFullLabelledLaw R dR q hq h1)
        (fun E=>E.image (Prod.map (finCongr hR) (finCongr hR)))).mass
      (ε+2*ζ+2*probability P (fun a=>firstLateEmpty K n a.1=none)) := by
  classical
  dsimp only
  intro hPrefix
  let T := initCanonical (univ : Finset V) r hr
  let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) n []
  let P := mapLaw (orderedTrueTape G W n T) m
  let marker := fun x=>(refMacroCountPath R W n x,refMacroExactMarkPath R W n dR x)
  let Q₀ := mapLaw (criticalReferenceTFLaw R q hq h1) marker
  let Q := mapLaw Q₀ (criticalExactPrefixCast W n hR)
  let C := nativeFillClosedGraph r q hq h1 ∘ nativeVisibleClosedGraph W K n r
  let C₀ := nativeFillClosedGraph R.card q hq h1 ∘ nativeVisibleClosedGraph W K n R.card
  let h' (a : CriticalExactPrefixTape W n r) := firstLateEmpty K n a.1=none
  let h₀ (a : CriticalExactPrefixTape W n R.card) := firstLateEmpty K n a.1=none
  have hTV := native_true_labelled_adjacency_vs_completed_prefix_average G hTF W r K n hr hn d hCap q hq h1 ε hε hHole
  have hRef := native_reference_labelled_adjacency_vs_completed_prefix R W K n (hR.symm ▸ hWR)
    (hR.symm ▸ hn) dR q hq h1
  have hCast := eventTVBound_pushMass hRef (fun E=>E.image (Prod.map (finCongr hR) (finCongr hR)))
  change EventTVBound (mapLaw (nativeReferenceFullLabelledLaw R dR q hq h1) _).mass
    (mapLaw (applyFiniteRandomKernel Q₀ C₀) _).mass (probability Q₀ h₀) at hCast
  rw [native_reference_commute_card_cast hR] at hCast
  have hMiddle := native_exact_prefix_completed_graph_contracts W K n r q hq h1 P Q ζ hPrefix
  have hProb : probability Q₀ h₀=probability Q h' := by
    rw [late_probability_eq_eventmass Q₀ h₀,late_probability_eq_eventmass Q h']
    unfold eventMass
    change (∑ a∈univ.filter h₀,Q₀.mass a)=
      ∑ a∈univ.filter h',pushMass (criticalExactPrefixCast W n hR) Q₀.mass a
    rw [eventMass_pushMass]
    congr 1
    ext x
    simp [h₀,h',criticalExactPrefixCast_first]
  have hQ := native_probability_event_le_of_eventTV P Q ζ hPrefix h'
  change EventTVBound _ _ (probability P h'+ε) at hTV
  rw [hProb] at hCast
  intro E
  have hBound := eventTVBound_triangle hTV (eventTVBound_triangle hMiddle (fun S=>by
    rw [abs_sub_comm]
    exact hCast S)) E
  exact hBound.trans (by linarith only [hQ])


theorem native_actual_critical_whole_labelled_tv_given_hole
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (R : Finset Z) (W r K n : ℕ) (hr : r≤(univ : Finset V).card) (hn : n≤r) (d : V) (dR : Z)
    (hR : R.card=r) (hWR : r≤W+2)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (ε ζ : ℝ) (hε : 0≤ε)
    (hHole : ∀ j≤n,∀ w,0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G W j (initCanonical univ r hr) w
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq h1)≤ε) :
    let T := initCanonical (univ : Finset V) r hr
    let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) n []
    let P := mapLaw (orderedTrueTape G W n T) m
    let marker := fun x=>(refMacroCountPath R W n x,refMacroExactMarkPath R W n dR x)
    let Q₀ := mapLaw (criticalReferenceTFLaw R q hq h1) marker
    let Q := mapLaw Q₀ (criticalExactPrefixCast W n hR)
    EventTVBound P.mass Q.mass ζ →
    EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
      (mapLaw (nativeReferenceFullLabelledLaw R dR q hq h1)
        (fun E=>E.image (Prod.map (finCongr hR) (finCongr hR)))).mass
      (ε+2*ζ+2*probability P (fun a=>firstLateEmpty K n a.1=none)) := by
  apply native_actual_critical_whole_labelled_tv_given_hole_average G hTF R W r K n hr hn d dR hR hWR hCap q hq h1 ε ζ hε
  exact native_stop_hole_average_bill G (initCanonical univ r hr) W K n hCap _ ε hε hHole

#print axioms native_actual_critical_whole_labelled_tv_given_hole_average

end
end JSP960.CriticalQuery.FixedSample
