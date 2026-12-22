module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSymmetricRow
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physicalC_roster_norms (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (hh : 0<h)
    (hRows : ∀ e : CutEdge g,((physicalCatalog g T hw).offers e).card ≤ (2*h:ℝ)) :
    let C := degreeGatePhysicalC g T hw h
    ‖C‖≤4 ∧ ‖degreeGateConjugate degreeGateToEuclidean C‖≤4 := by
  intro C
  let A := degreeGateConjugate degreeGateToEuclidean C
  let S (e : CutEdge g) := univ.filter (fun j : CutEdge g=>degreeGateAdjWitness T e.1 j.1)
  have hS (u : EuclideanSpace ℝ (CutEdge g)) (i : CutEdge g) : (A u) i=(∑ j∈S i,u j)/h := by
    unfold A C
    rw [degree_gate_euclidean_apply]
    simp_rw [degree_gate_physicalC_entry,degreeGateNormalizedAdj,degree_gate_adj_is_indicator,
      ite_div,zero_div,ite_mul,zero_mul]
    rw [show (∑ j∈S i,u j)=(∑ j,if degreeGateAdjWitness T i.1 j.1 then u j else 0) from sum_filter _ _]
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hSym (i j : CutEdge g) : j∈S i↔i∈S j := by
    simp only [S,mem_filter,mem_univ,true_and]
    exact degree_gate_adj_witness_symm T i.1 j.1
  have hCount (i : CutEdge g) : ((S i).card:ℝ)≤4*h := by
    let u : EuclideanSpace ℝ (CutEdge g) := degreeGateToEuclidean (fun _=>1)
    have h1 := hS u i
    have h2 := degree_gate_physicalC_row_apply g T hw h (fun _=>1) i
    have h3 : (A u) i=C (fun _=>1) i := by
      change (degreeGateToEuclidean (C (degreeGateToEuclidean.symm u))) i=_
      change C (degreeGateToEuclidean.symm u) i=_
      rw [show degreeGateToEuclidean.symm u=(fun _=>1) from degreeGateToEuclidean.symm_apply_apply _]
    rw [h3] at h1
    change C (fun _=>1) i=_ at h2
    have hU (j : CutEdge g) : u j=1 := rfl
    simp only [hU,sum_const,nsmul_eq_mul,mul_one] at h1
    rw [h2] at h1
    norm_num at h1
    have hE := (div_left_inj₀ hh.ne').mp h1
    rw [←hE]
    linarith only [hRows i]
  constructor
  · apply C.opNorm_le_bound (by norm_num)
    intro f
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs,show C f i=degreeGatePhysicalC g T hw h f i from rfl,
      degree_gate_physicalC_row_apply,abs_div,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    calc
      _≤∑ q∈(physicalCatalog g T hw).offers i,2*‖f‖ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _=>?_ )
        have h1 : |f ((physicalCatalog g T hw).left i q)|≤‖f‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm f ((physicalCatalog g T hw).left i q)
        have h2 : |f ((physicalCatalog g T hw).right i q)|≤‖f‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm f ((physicalCatalog g T hw).right i q)
        exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
      _≤_ := by
        rw [sum_const,nsmul_eq_mul]
        have H := mul_le_mul_of_nonneg_right (hRows i) (show 0≤2*‖f‖ by positivity)
        linarith only [H]
  · have he := degree_gate_euclidean_symmetric_roster_norm A S h (4*h) hh (by positivity) hCount hSym hS
    exact he.trans_eq (by field_simp)

theorem degree_gate_physical_gram_norm_le (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h ζ : ℝ) (hh : 0<h) (hζ : 0≤ζ) (hζ1 : ζ≤1)
    (hRows : ∀ i : CutEdge g,|degreeGateIncDegree T i.1/h-1|≤ζ ∧
      ((physicalCatalog g T hw).offers i).card≤(2*h:ℝ)) :
    ‖degreeGateSignedGram univ (degreeGatePhysicalWeight g T)‖≤6*h := by
  let G := degreeGateSignedGram univ (degreeGatePhysicalWeight g T)
  let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
  let I : EuclideanSpace ℝ (CutEdge g) →L[ℝ] EuclideanSpace ℝ (CutEdge g) := 1
  let E := G-h • I-h • A
  have hE : ‖E‖≤h*ζ := degree_gate_physical_gram_noise_norm g T hw h ζ hh hζ (fun i=>(hRows i).1)
  have hA : ‖A‖≤4 := (degree_gate_physicalC_roster_norms g T hw h hh (fun i=>(hRows i).2)).2
  have hI : ‖I‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simp [I]
  have hNorm := (norm_add_le (E+h • I) (h • A)).trans (add_le_add_left (norm_add_le E (h • I)) _)
  have hC : E+h • I+h • A=G := by dsimp [E]; abel
  rw [hC] at hNorm
  refine hNorm.trans ?_
  have HI : ‖h • I‖≤h := (norm_smul_le h I).trans (by rw [Real.norm_of_nonneg hh.le]; simpa using mul_le_mul_of_nonneg_left hI hh.le)
  have HA : ‖h • A‖≤4*h := (norm_smul_le h A).trans (by rw [Real.norm_of_nonneg hh.le]; exact (mul_le_mul_of_nonneg_left hA hh.le).trans_eq (mul_comm h 4))
  have H := mul_le_mul_of_nonneg_left hζ1 hh.le
  linarith only [hE,H,HA,HI]

end
end JSP960.BookPrivateCavity
