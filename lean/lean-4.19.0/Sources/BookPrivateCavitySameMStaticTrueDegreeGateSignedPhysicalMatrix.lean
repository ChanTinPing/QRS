module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedEuclideanRows
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedIncidence
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelSymmetry
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

def degreeGatePhysicalC (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q) (h : ℝ) :
    ResourceOp (CutEdge g) :=
  ((physicalCatalog g T hw).degreeGateIncidence (degree_gate_physical_catalog_incident g T hw)).transition h

theorem degree_gate_physicalC_row_apply (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (f : CutEdge g→ℝ) (i : CutEdge g) :
    let C := physicalCatalog g T hw
    (degreeGatePhysicalC g T hw h f) i=(∑ q∈C.offers i,(f (C.left i q)+f (C.right i q)))/h := by
  intro C
  unfold degreeGatePhysicalC
  rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
  change (∑ q∈(C.offers i).attach,(f (C.left i q.1)+f (C.right i q.1)))/h=_
  rw [sum_attach (C.offers i) (fun q=>f (C.left i q)+f (C.right i q))]

set_option maxHeartbeats 850000 in
theorem degree_gate_physicalC_entry (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (i j : CutEdge g) :
    degreeGateOperatorEntry (degreeGatePhysicalC g T hw h) i j=degreeGateNormalizedAdj T h i.1 j.1 := by
  let C := physicalCatalog g T hw
  let F (t : Offer) : ℝ := if j.1≠i.1 ∧ j.1∈t.edges then 1 else 0
  rw [degreeGateOperatorEntry,degree_gate_physicalC_row_apply]
  have hLoc (q : CutFace T) (hq : q∈C.offers i) :
      (Pi.single (M := fun _ : CutEdge g => ℝ) j 1) (C.left i q)+(Pi.single (M := fun _ : CutEdge g => ℝ) j 1) (C.right i q)=F q.1 := by
    have hqL := degree_gate_physical_triangle_labelled g T hw i q hq
    change q.1.edges.toFinset={i.1,(C.left i q).1,(C.right i q).1} ∧ _ at hqL
    have hp : q.1.edges.toFinset.erase i.1={(C.left i q).1,(C.right i q).1} := by
      rw [hqL.1]
      simp [show i.1≠(C.left i q).1 from fun h=>hqL.2.1 (Subtype.ext h),
        show i.1≠(C.right i q).1 from fun h=>hqL.2.2.1 (Subtype.ext h)]
    have heq (l : CutEdge g) : (Pi.single (M := fun _ : CutEdge g => ℝ) j 1) l = if l.1=j.1 then 1 else 0 := by
      rw [Pi.single_apply]
      simp only [Subtype.ext_iff]
    simp_rw [heq]
    have hSum : (∑ l∈{(C.left i q).1,(C.right i q).1},if l=j.1 then (1:ℝ) else 0)=
        (if (C.left i q).1=j.1 then 1 else 0)+(if (C.right i q).1=j.1 then 1 else 0) := by
      rw [sum_insert (by
        simp only [Finset.mem_singleton]
        exact fun hx=>hqL.2.2.2 (Subtype.ext hx)),sum_singleton]
    rw [←hSum]
    rw [←hp,Finset.sum_ite_eq']
    unfold F
    simp only [mem_erase,List.mem_toFinset]
  rw [sum_congr rfl hLoc,degree_gate_physical_offer_support_sum g T hw i F]
  unfold degreeGateNormalizedAdj degreeGateTriangleAdj F
  by_cases hi : i.1=j.1
  · simp [hi]
  · have hj := Ne.symm hi
    simp only [hj,ne_eq,hi,not_false_eq_true,true_and,ite_false]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_filter]

theorem degree_gate_physicalC_symmetric_entries (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (i j : CutEdge g) :
    degreeGateOperatorEntry (degreeGatePhysicalC g T hw h) i j=
      degreeGateOperatorEntry (degreeGatePhysicalC g T hw h) j i := by
  rw [degree_gate_physicalC_entry,degree_gate_physicalC_entry]
  unfold degreeGateNormalizedAdj degreeGateTriangleAdj
  simp only [eq_comm, and_comm]

theorem degree_gate_physicalC_euclidean_semigroup (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s : ℝ) :
    let A := degreeGatePhysicalC g T hw h
    let B := degreeGateConjugate degreeGateToEuclidean A
    ‖exp ((-s) • B)‖≤‖exp ((-s) • A)‖ := by
  intro A B
  have hSym := degree_gate_euclidean_operator_symm A (degree_gate_physicalC_symmetric_entries g T hw h)
  have hSelf : IsSelfAdjoint B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun u v=> (hSym u v).symm)
  have hE := degree_gate_signed_selfadjoint_exp B s hSelf
  have hEE := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hE
  let L := degreeGateToEuclidean (E:=CutEdge g)
  let F := exp ((-s) • A)
  have hEntry (i j : CutEdge g) : degreeGateOperatorEntry F i j = degreeGateOperatorEntry F j i := by
    have hEin (i : CutEdge g) : L (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
    have hI := hEE (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [←hEin] at hI
    change ⟪(exp ((-s) • B)) (L (Pi.single i 1)),L (Pi.single j 1)⟫=
      ⟪L (Pi.single i 1),(exp ((-s) • B)) (L (Pi.single j 1))⟫ at hI
    have hF (j : CutEdge g) : (exp ((-s) • B)) (L (Pi.single j 1))=L (F (Pi.single j 1)) :=
      degree_gate_conjugate_exp L A (-s) (Pi.single j 1)
    simp only [hEin,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left] at hI
    have hFi (i j : CutEdge g) : (exp ((-s) • B)) (EuclideanSpace.single j 1) i=degreeGateOperatorEntry F i j := by
      rw [←hEin,hF]
      rfl
    simpa only [hFi,starRingEnd_apply,star_trivial,one_mul] using hI.symm
  have hNorm := degree_gate_euclidean_from_symmetric_max_rows F hEntry
  change ‖degreeGateConjugate L F‖≤‖F‖ at hNorm
  rw [show degreeGateConjugate L F=exp ((-s) • B) by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := L.surjective v
    rw [degree_gate_conjugate_apply]
    exact (degree_gate_conjugate_exp L A (-s) w).symm
    ] at hNorm
  exact hNorm

end
end JSP960.BookPrivateCavity
