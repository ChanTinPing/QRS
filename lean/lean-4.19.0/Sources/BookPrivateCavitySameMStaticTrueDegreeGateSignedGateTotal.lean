module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedParentPair
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_fixed_gate_actual_total (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) (R : ℝ) (_hR : 0≤R)
    (hRow : ∀ i : CutEdge g,((physicalCatalog g T hw).offers i).card≤R) :
    let C := physicalCatalog g T hw
    (∑ i : CutEdge g,∑ q∈C.offers i,if degreeGateAttenuated i.1 q.1 τ.1 then (1:ℝ) else 0)≤6*R := by
  intro C
  let k := fun (i : Edge) (q : Offer)=>if degreeGateAttenuated i q τ.1 then (1:ℝ) else 0
  have hEdge (i : CutEdge g) : (∑ q∈C.offers i,k i.1 q.1)=∑ q∈T,if i.1∈q.edges then k i.1 q else 0 := by
    rw [degree_gate_physical_offer_support_sum g T hw i (k i.1),sum_filter]
  change (∑ i : CutEdge g,∑ q∈C.offers i,k i.1 q.1)≤_
  simp_rw [hEdge]
  rw [sum_comm]
  have hMask (q : Offer) (hq : q∈T) :
      (∑ i : CutEdge g,if i.1∈q.edges then k i.1 q else 0)=∑ i∈q.edges.toFinset,k i q := by
    rw [univ_eq_attach,sum_attach g.toFinset (fun i=>if i∈q.edges then k i q else 0),←sum_filter]
    have hEq : (g.toFinset.filter fun i=>i∈q.edges)=q.edges.toFinset := by
      ext i
      simp only [mem_filter,List.mem_toFinset]
      exact ⟨And.right,fun hi=>⟨eligible_iff_edges.mp (hw q hq) i hi,hi⟩⟩
    rw [hEq]
  have hEach (q : Offer) (_hq : q∈T) :
      (∑ i∈q.edges.toFinset,k i q)≤2*(∑ j∈τ.1.edges.toFinset,if j∈q.edges then (1:ℝ) else 0) := by
    by_cases hqτ : q=τ.1
    · subst q
      have h0 : (∑ i∈τ.1.edges.toFinset,k i τ.1)=0 := by simp [k,degreeGateAttenuated]
      rw [h0]
      exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _=>by positivity))
    · by_cases hBoth : ∃ j∈τ.1.edges,j∈q.edges
      · obtain ⟨j,hjτ,hjq⟩ := hBoth
        change (∑ i∈q.edges.toFinset,if degreeGateAttenuated i q τ.1 then (1:ℝ) else 0)≤_
        rw [degree_gate_parent_affected_total q τ.1 hqτ j hjq hjτ]
        have h1 : (1:ℝ)≤∑ j∈τ.1.edges.toFinset,if j∈q.edges then (1:ℝ) else 0 := by
          have H := single_le_sum (f:=fun j=>if j∈q.edges then (1:ℝ) else 0)
            (fun x hx=>by positivity) (List.mem_toFinset.mpr hjτ)
          simpa [hjq] using H
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (show (0:ℝ)≤2 by norm_num)
      · have hZ (i : Edge) : ¬degreeGateAttenuated i q τ.1 := by
          rintro ⟨_,j,hq',_,hτ'⟩
          exact hBoth ⟨j,hτ',hq'⟩
        simp [k,hZ]
  calc
    _ = ∑ q∈T,∑ i∈q.edges.toFinset,k i q := sum_congr rfl hMask
    _ ≤ ∑ q∈T,2*(∑ j∈τ.1.edges.toFinset,if j∈q.edges then (1:ℝ) else 0) := sum_le_sum hEach
    _ = 2*(∑ j∈τ.1.edges.toFinset,degreeGateIncDegree T j) := by
      rw [←mul_sum,sum_comm]
      simp only [degreeGateIncDegree,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      have hJ (j : Edge) (hj : j∈τ.1.edges.toFinset) : degreeGateIncDegree T j≤R := by
        have hjG := eligible_iff_edges.mp (hw τ.1 τ.2) j (List.mem_toFinset.mp hj)
        let jj : CutEdge g := ⟨j,List.mem_toFinset.mpr hjG⟩
        rw [←degree_gate_physical_offer_support_card g T hw jj]
        exact hRow jj
      have hB := sum_le_sum hJ
      have hf : (∑ j∈τ.1.edges.toFinset,degreeGateIncDegree T j)≤3*R := by
        simpa [sum_const,nsmul_eq_mul,degree_gate_offer_card] using hB
      exact (mul_le_mul_of_nonneg_left hf (by norm_num)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity
