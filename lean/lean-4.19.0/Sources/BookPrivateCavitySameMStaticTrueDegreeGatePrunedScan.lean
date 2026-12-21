module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualClockTape
public import BookPrivateCavitySameMStaticTrueDegreeGateSynchronized
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_scan_skip_ineligible (A : List Offer) (G : Finset Edge) (S : Finset Offer)
    (hNo : ∀ t∈S,¬t.edges.toFinset⊆G) :
    degreeGateSetScan (fun _=>true) A G =
      degreeGateSetScan (fun _=>true) (A.filter fun t=>decide (t∉S)) G := by
  induction A generalizing G with
  | nil => rfl
  | cons t A ih =>
    by_cases hs : t∈S
    · have he : degreeGateSetStep (fun _=>true) G t=G := by simp [degreeGateSetStep,hNo t hs]
      simp only [List.filter_cons,hs,not_true_eq_false,decide_false,if_false]
      change degreeGateSetScan (fun _=>true) A (degreeGateSetStep (fun _=>true) G t)=_
      rw [he,ih G hNo]
      rfl
    · simp only [List.filter_cons,hs,not_false_eq_true,decide_true,if_true]
      change degreeGateSetScan (fun _=>true) A (degreeGateSetStep (fun _=>true) G t)=
        degreeGateSetScan (fun _=>true) (A.filter fun t=>decide (t∉S)) (degreeGateSetStep (fun _=>true) G t)
      apply ih
      intro t ht hh
      exact hNo t ht (hh.trans (degree_gate_setstep_subset _ _ _))

theorem degree_gate_pruned_cannot_accept (G : Graph) (S : Finset Offer) (t : Offer) (ht : t∈S) :
    ¬t.edges.toFinset⊆(degreeGateFiltered G S).toFinset := by
  intro H
  have hA : (t.a,t.b)∈(degreeGateFiltered G S).toFinset := H (by simp [Offer.edges])
  have hC := List.mem_toFinset.mp hA
  have hB : (t.a,t.b)∉t.edges := by
    simp only [degreeGateFiltered,List.mem_filter,decide_eq_true_eq] at hC
    exact hC.2 _ ht
  exact hB (by simp [Offer.edges])

/-- Moving chosen gates to time zero yields exactly the rank experiment
on the graph with their resources already absent; no residual tie
or rank conditional is inserted. -/
theorem degree_gate_native_pruned_scan (G : Graph) (A : List Offer) (S : Finset Offer)
    (hG : ∀ t∈S,Eligible G t)
    (hD : (A.filter fun t=>decide (t∈S)).Pairwise fun t q=>Disjoint t.edges.toFinset q.edges.toFinset)
    (hS : S⊆A.toFinset) :
    degreeGateSetScan (fun _=>true)
      ((A.filter fun t=>decide (t∈S))++(A.filter fun t=>decide (t∉S))) G.toFinset =
    degreeGateSetScan (fun _=>true) A (degreeGateFiltered G S).toFinset := by
  let B := A.filter (fun t=>decide (t∈S))
  let P := A.filter (fun t=>decide (t∉S))
  have hL (t : Offer) (ht : t∈B) : Eligible G t :=
    hG t (of_decide_eq_true (List.mem_filter.mp ht).2)
  have hBE : B.toFinset=S := by
    ext t
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
    · intro h
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (hS h),decide_eq_true h⟩)
  have hPrem := degree_gate_prune_is_zero_initial G B hD hL
  rw [hBE] at hPrem
  change degreeGateSetScan (fun _=>true) (B++P) G.toFinset = _
  unfold degreeGateSetScan at *
  rw [List.foldl_append,hPrem]
  exact (degree_gate_scan_skip_ineligible A _ S (degree_gate_pruned_cannot_accept G S)).symm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
