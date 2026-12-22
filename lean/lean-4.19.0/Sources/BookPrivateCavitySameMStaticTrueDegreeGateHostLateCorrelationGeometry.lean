module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalCorrelationRates
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalGramNorm
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingLiveRows
@[expose] public section

namespace JSP960.BookPrivateCavity
open Real Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators RealInnerProductSpace
noncomputable section

set_option maxHeartbeats 800000 in
theorem degree_gate_physical_late_correlation_geometry (N r : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hTriple : ¬degreeGateTripleLarge N r g) (x ζ P : ℝ)
    (hx : 1≤x) (hζ : 1/x≤ζ) (hζ1 : ζ≤1) (hPx : (r+4:ℕ)≤2*x)
    (hP : 6≤P) (hPr : 16*(1+(r+4:ℕ))≤P^2) :
    let h := x^2
    let C := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean C
    let b := fun i : CutEdge g=>EuclideanSpace.single i (1:ℝ)
    let G := degreeGateSignedGram univ (degreeGatePhysicalWeight g T)
    (∀ i : CutEdge g, |degreeGateIncDegree T i.1/h-1|≤ζ ∧ ((physicalCatalog g T hw).offers i).card≤2*h)→
    (∀ i,‖A (b i)‖≤2/x ∧ ‖A (A (b i))‖≤P/h) ∧
    (∀ i j : CutEdge g, |h*⟪A (b i),A (b j)⟫-(if i=j then 2 else 0)|≤2*ζ) ∧ ‖G‖≤P*h := by
  intro h C A b G hRows
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hh : 0<h := by dsimp [h]; positivity
  have hP0 : 0≤P := by linarith
  have hz0 : 0≤ζ := (one_div_pos.mpr hx0).le.trans hζ
  have hRow (i : Edge) (hi : i∈g) : degreeGateIncDegree T i≤2*h := by
    let j : CutEdge g := ⟨i,List.mem_toFinset.mpr hi⟩
    have H := (abs_le.mp (hRows j).1).2
    have h2 : degreeGateIncDegree T i/h≤2 := by change degreeGateIncDegree T i/h-1≤ζ at H; linarith
    exact (div_le_iff₀ hh).mp h2
  refine ⟨?_,?_,?_⟩
  · intro i
    have hE := degree_gate_physical_euclidean_column_norms N r g T hw hG hTriple h hh hRow i
    refine ⟨le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
      (hE.1.trans_eq (by unfold h; rw [div_pow]; norm_num)),?_⟩
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    have hB := div_le_div_of_nonneg_right hPr (sq_nonneg h)
    exact hE.2.trans (hB.trans_eq (by rw [div_pow]))
  · intro i j
    rw [degree_gate_physical_quadratic_covariance g T hw h hh i j]
    by_cases he : i=j
    · subst j
      rw [ite_eq_left rfl,degree_gate_walk2_diagonal g T hw]
      have hEq : 2*degreeGateIncDegree T i.1/h-2=2*(degreeGateIncDegree T i.1/h-1) := by ring
      rw [hEq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left (hRows i).1 (by norm_num)
    · rw [ite_eq_right he,sub_zero,abs_of_nonneg
        (div_nonneg (degree_gate_walk2_nonnegative g.toFinset T i.1 j.1) hh.le)]
      have hW := degree_gate_walk2_offdiag N r g T hw hG
        (fun x y w hx hy hw hxy hxw hyw=>(degree_gate_triple_labelset_of_no_large N r g
          (fun e he=>(hG e he).1) hTriple x y w hx hy hw hxy hxw hyw).le)
        i.1 j.1 (List.mem_toFinset.mp i.2) (List.mem_toFinset.mp j.2) (fun k=>he (Subtype.ext k))
      calc
        _≤ (2*x)/h := div_le_div_of_nonneg_right (hW.trans hPx) hh.le
        _=2*(1/x) := by dsimp [h]; field_simp
        _≤_ := mul_le_mul_of_nonneg_left hζ (by norm_num)
  · exact (degree_gate_physical_gram_norm_le g T hw h ζ hh hz0 hζ1 hRows).trans
      (mul_le_mul_of_nonneg_right hP hh.le)

end
end JSP960.BookPrivateCavity
