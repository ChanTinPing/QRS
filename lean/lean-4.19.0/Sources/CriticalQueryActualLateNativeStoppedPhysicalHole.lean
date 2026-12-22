module

public import CriticalQueryActualLateNativeHoleOccupation
public import CriticalQueryActualLateTrueSampleSupport
public import CriticalQueryTrueResidualCommonHole
@[expose] public section

/-! Every positive production stopped tape is a genuine closed physical
hole, and its quota spends exactly the number of popped retained sites. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_path_mean_atom {A : Type*} [Fintype A] [DecidableEq A] (P : FiniteLaw A) (a : A) :
    pathMean P (fun x=>if x=a then 1 else 0)=P.mass a := by
  unfold pathMean
  rw [sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

set_option maxHeartbeats 1600000 in
theorem native_true_tape_has_positive_sample_witness
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W j : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedTrueTape G W j T).mass w) :
    ∃ S∈T.state.unseen.powersetCard T.quota,0<(orderedSampleTape G W S j T).mass w := by
  classical
  let X := Path (IntegerAction W×OrderedArrival W V) j
  let Y := retainedSliceLaw T.state.unseen T.quota T.valid
  let f (x : X) := if x=w then (1:ℝ) else 0
  have h := native_true_joint_tape_mean G T W j hCap f
  change pathMean (join Y (fun S=>orderedSampleTape G W S j T)) (fun z=>f z.2)=
    pathMean (orderedTrueTape G W j T) f at h
  rw [pathMean_join_exact] at h
  have hA (P : FiniteLaw X) : pathMean P f=P.mass w := native_path_mean_atom P w
  simp_rw [hA] at h
  by_contra! hb
  have hh : pathMean Y (fun S=>(orderedSampleTape G W S j T).mass w)=0 := by
    unfold pathMean
    apply sum_eq_zero
    intro S _
    by_cases hS : S∈T.state.unseen.powersetCard T.quota
    · have hZero := le_antisymm (hb S hS) ((orderedSampleTape G W S j T).nonneg w)
      simp [hZero]
    · have hZero : Y.mass S=0 := by unfold Y retainedSliceLaw; exact ite_eq_right hS
      simp [hZero]
  exact hw.ne' (h.symm.trans hh)

set_option maxHeartbeats 1800000 in
theorem native_actual_late_stop_is_closed_physical_hole
    (G : SimpleGraph V) [DecidableRel G.Adj] (W r K j : ℕ)
    (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j) :
    let F := orderedForwardCursor G W j (initCanonical univ r hr) w
    active F.state.queue=[] ∧ F.state.unseen=residualClosedHole G univ F.state.processed ∧
      K≤F.state.processed.card ∧ F.state.processed.card≤j ∧ F.state.processed.card+F.quota=r := by
  let T := initCanonical (univ : Finset V) r hr
  let F := orderedForwardCursor G W j T w
  let L := chronologicalOrderedBirths (finalHistory j [] w)
  obtain ⟨hE,hN,hL,hK,hQ⟩:=true_visible_stop_exact_geometry G W r K j hr hj d hCap w hw hStop
  obtain ⟨S,hS,hwS⟩:=native_true_tape_has_positive_sample_witness G T W j hCap w hw
  have hClosed := ordered_sample_true_closed_hole G univ S r W j hr hS hCap w hwS hE
  have hPL : F.state.processed.card=L.length := by rw [←hL,List.toFinset_card_of_nodup hN]
  have hLen : ([] : List (IntegerAction W×OrderedArrival W V)).length+j≤r := by simpa using hj
  have hPath : 0<(pathLaw (orderedTrueKernel G T W) [] j).mass w := by
    have he : orderedTrueTape G W j T=pathLaw (orderedTrueKernel G T W) [] j :=
      ordered_true_tape_is_path_law G T W j []
    rwa [←he]
  have hInv := (true_ordered_ordinal_path G T W r j d [] (true_ordered_ordinal_initial G W r hr d)
    hLen hCap w hPath).2
  have hFine : F=orderedFineCursor G T W (finalHistory j [] w) :=
    ordered_forward_equals_fine_cursor G T W j [] w
  have hJ : F.state.processed.card≤j := by
    rw [hFine]
    exact hInv.1.proc.trans_eq (by rw [length_finalHistory_ordinal]; simp)
  change active F.state.queue=[] ∧ F.state.unseen=residualClosedHole G univ F.state.processed ∧
    K≤F.state.processed.card ∧ F.state.processed.card≤j ∧ F.state.processed.card+F.quota=r
  exact ⟨hE,hClosed.1, hPL ▸ hK,hJ,hPL ▸ hQ⟩

#print axioms native_actual_late_stop_is_closed_physical_hole
end
end JSP960.CriticalQuery.FixedSample
