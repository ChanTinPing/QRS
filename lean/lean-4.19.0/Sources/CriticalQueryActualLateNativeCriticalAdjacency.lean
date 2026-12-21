module

public import CriticalQueryActualLateNativeWholeAdjacencyTV
public import CriticalQueryActualLateNativeTFLabels
public import CriticalQueryPhysicalHostCodegree
@[expose] public section

/-! Actual whole labelled query law reduced to two genuine stochastic
gates: the total degree energy of the original terminal host and the
average law of its fixed-quota residual after the first late empty. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization
open scoped Topology
noncomputable section

theorem native_literal_tf_ordinal_transport {s r : ℕ} (h : s=r)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    mapLaw (nativeERResidualOrdinalLaw s q hq h1)
      (fun E=>E.image (Prod.map (finCongr h) (finCongr h)))=nativeERResidualOrdinalLaw r q hq h1 := by
  subst r
  have h₀ : (fun E : Finset (Fin s×Fin s)=>E.image (Prod.map (finCongr (rfl : s=s)) (finCongr (rfl : s=s))))=id := by
    funext E
    have h : Prod.map (finCongr (rfl : s=s)) (finCongr (rfl : s=s))=id := by
      funext z; cases z; rfl
    rw [h,image_id]
    rfl
  rw [h₀,native_mapLaw_id]

set_option maxHeartbeats 2600000 in
theorem native_true_critical_whole_labelled_adjacency_conditional (a : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) :
    ∃ η ξ : ℝ,∃ E : ℕ→ℝ,η=nativeCriticalEnergyTolerance a ∧ 0<η ∧ 0<ξ ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n ξ) z=false →
      ∀ r T : ℕ,∀ hr : r≤(univ : Finset (Fin n)).card,∀ d : Fin n,∀ _dR : Fin r,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(T:ℝ) → (T:ℝ)≤R^a →
      |(r:ℝ)*q-1|≤R^(-1/3+η) →
      (euclid (fun x=>degreeReal G x-D))^2≤R^(3+η/4) →
      ∃ hq : 0<q,∃ h1 : q<1,∀ ε : ℝ,0≤ε →
      nativeActualStopHoleTV G (initCanonical univ r hr) n (nativeLateStart T) T d q hq h1≤ε →
      EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
        (nativeERResidualOrdinalLaw r q hq h1).mass (ε+E n) := by
  obtain ⟨η,ξ,E,hηe,hη,hηL,hξ,hE,hPre⟩ := native_true_critical_closed_component_prefix a ha ha'
  let H := nativeCriticalLateMissErr a
  have hH : Tendsto H atTop (𝓝 0) := native_critical_late_empty_error_tendsto a (by linarith)
  let E' := fun n=>4*E n+2*H n
  have hE' : Tendsto E' atTop (𝓝 0) := by
    simpa only [E',mul_zero,add_zero] using (hE.const_mul (4:ℝ)).add (hH.const_mul (2:ℝ))
  refine ⟨η,ξ,E',hηe,hη,hξ,hE',?_⟩
  filter_upwards [hPre,eventually_ge_atTop (4:ℕ)] with n hPre hn
  intro z hG r T hr d dR
  dsimp only
  intro hrL hrU hTL hTU hWin hEnergy
  let G := terminalSampleHost n z
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean G
  let q := D/((n:ℝ)-1)
  let K := nativeLateStart T
  let A := initCanonical (univ : Finset (Fin n)) r hr
  let S : Finset (Fin r) := univ
  let m := chronologicalMarkedReadout (actualLateMaskMarkSet G n r 0 0 d) T []
  let P := mapLaw (orderedTrueTape G n T A) m
  have hS : S.card=r := by simp [S]
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hR1 : 1≤R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hRT : T≤r := by
    have h := (hTU.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : a≤1)).trans_eq
      (Real.rpow_one R))).trans hrL
    exact_mod_cast h
  have hrW : r≤n+2 := by
    have hh : r≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
    omega
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [Finset.card_univ,Fintype.card_fin] at h
    omega
  have hTF : NoTriangle G := physical_terminal_sampleHost_isTriangleFree n z
  obtain ⟨hq,h1,hTV,_,hMiss⟩ := hPre z hG r T hr d dR hrL hrU hTL hTU hWin hEnergy
  refine ⟨hq,h1,?_⟩
  intro ε hε hHole
  have hTape : orderedTrueTape G n T A=pathLaw (orderedTrueKernel G A n) [] T :=
    ordered_true_tape_is_path_law G A n T []
  have hWhole := native_actual_critical_whole_labelled_tv_given_hole_average G hTF S n r K T hr hRT d dR
    hS hrW hCap q hq h1 ε (E n) hε hHole
  dsimp only at hWhole
  have hWhole' := hWhole (by rw [hTape]; exact hTV)
  rw [native_reference_labelled_full_is_literal_TF,native_literal_tf_ordinal_transport] at hWhole'
  have hMiss' : probability P (fun a=>firstLateEmpty K T a.1=none)≤E n+H n := by
    unfold P
    rw [hTape]
    exact hMiss
  intro EV
  refine (hWhole' EV).trans ?_
  change ε+2*E n+2*probability P (fun a=>firstLateEmpty K T a.1=none)≤ε+E' n
  unfold E'
  linarith only [hMiss']

#print axioms native_true_critical_whole_labelled_adjacency_conditional
end
end JSP960.CriticalQuery.FixedSample
