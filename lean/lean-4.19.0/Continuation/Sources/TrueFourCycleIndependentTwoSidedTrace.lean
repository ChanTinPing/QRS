module

-- Unverified source: exact noncommuting trace expansion and its natural C4 normalization.
public import TrueFourCycleIndependentTwoSidedGramLedger
public import BookPrivateCavitySameMC4Walk
@[expose] public section

/-! Only cyclicity of trace is used to group quartic words. The
alternating word is not identified with the adjacent quadratic term. -/
namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.BookPrivateCavity.SameM
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem two_side_trace_cycle_four (A B C D : Matrix I I ℝ) :
    Matrix.trace (A*B*C*D)=Matrix.trace (B*C*D*A) := by
  rw [show A*B*C*D=A*(B*C*D) by simp only [mul_assoc],Matrix.trace_mul_comm]

theorem two_side_trace_four_expansion (B E : Matrix I I ℝ) :
    Matrix.trace ((B+E)^4)-Matrix.trace (B^4) =
      4*Matrix.trace (B^3*E)+4*Matrix.trace (B^2*E^2)+
      2*Matrix.trace (B*E*B*E)+4*Matrix.trace (B*E^3)+Matrix.trace (E^4) := by
  have h1 := two_side_trace_cycle_four E B B B
  have h2 := (two_side_trace_cycle_four B E B B).trans h1
  have h3 := (two_side_trace_cycle_four B B E B).trans h2
  have h4 := two_side_trace_cycle_four E B B E
  have h5 := (two_side_trace_cycle_four E E B B).trans h4
  have h6 := (two_side_trace_cycle_four B E E B).trans h5
  have h7 := two_side_trace_cycle_four E B E B
  have h8 := two_side_trace_cycle_four E B E E
  have h9 := (two_side_trace_cycle_four E E B E).trans h8
  have h10 := (two_side_trace_cycle_four E E E B).trans h9
  have hExpansion : (B+E)^4 =
      B^4 + (B*B*B*E+B*B*E*B+B*E*B*B+E*B*B*B) +
        (B*B*E*E+B*E*E*B+E*E*B*B+E*B*B*E) +
        (B*E*B*E+E*B*E*B) + (B*E*E*E+E*B*E*E+E*E*B*E+E*E*E*B) + E^4 := by
    noncomm_ring
  have hA : B^3*E=B*B*B*E := by noncomm_ring
  have hB : B^2*E^2=B*B*E*E := by noncomm_ring
  have hC : B*E^3=B*E*E*E := by noncomm_ring
  rw [hExpansion,hA,hB,hC]
  simp only [Matrix.trace_add,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  ring

omit [DecidableEq I] in
theorem two_side_trace_mul_entries (A B : Matrix I I ℝ) :
    Matrix.trace (A*B)=∑ i,∑ j,A i j*B j i := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]

def twoSideFrobSq (A : Matrix I I ℝ) : ℝ := ∑ i,∑ j,(A i j)^2

omit [DecidableEq I] in
theorem two_side_frobsq_nonneg (A : Matrix I I ℝ) : 0≤twoSideFrobSq A :=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

omit [DecidableEq I] in
theorem two_side_frobsq_eq_trace (A : Matrix I I ℝ) : twoSideFrobSq A=Matrix.trace (A*Aᵀ) := by
  rw [two_side_trace_mul_entries]
  simp only [twoSideFrobSq,transpose_apply,sq]

omit [DecidableEq I] in
theorem two_side_trace_mul_cs (A B : Matrix I I ℝ) :
    |Matrix.trace (A*B)|≤Real.sqrt (twoSideFrobSq A*twoSideFrobSq B) := by
  let a (z : I×I) := A z.1 z.2
  let b (z : I×I) := B z.2 z.1
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I×I)) a b
  have ha : (∑ z : I×I,a z^2)=twoSideFrobSq A :=
    Fintype.sum_prod_type (fun z : I×I=>a z^2)
  have hb : (∑ z : I×I,b z^2)=twoSideFrobSq B := by
    rw [Fintype.sum_prod_type]
    unfold twoSideFrobSq b
    exact Finset.sum_comm
  have hab : (∑ z : I×I,a z*b z)=Matrix.trace (A*B) :=
    (Fintype.sum_prod_type (fun z : I×I=>a z*b z)).trans (two_side_trace_mul_entries A B).symm
  rw [ha,hb,hab] at h
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (mul_nonneg (two_side_frobsq_nonneg _) (two_side_frobsq_nonneg _))]
  exact h

theorem two_side_trace_Gram_identifications (B E : Matrix I I ℝ)
    (hB : Bᵀ=B) (hE : Eᵀ=E) :
    twoSideFrobSq (B*E)=Matrix.trace (B^2*E^2) ∧
      twoSideFrobSq (E^2)=Matrix.trace (E^4) := by
  constructor
  · rw [two_side_frobsq_eq_trace,Matrix.transpose_mul,hB,hE]
    have h : B*E*(E*B)=B*(E*E*B) := by simp only [mul_assoc]
    rw [h,Matrix.trace_mul_comm]
    rw [show E*E*B*B=(E*E)*(B*B) by simp only [mul_assoc],Matrix.trace_mul_comm,pow_two,pow_two]
  · rw [two_side_frobsq_eq_trace,pow_two,Matrix.transpose_mul,hE]
    congr 1
    noncomm_ring

theorem two_side_trace_four_common_bound (B E : Matrix I I ℝ)
    (hB : Bᵀ=B) (hE : Eᵀ=E) :
    let K := twoSideFrobSq (B*E)
    let J := twoSideFrobSq (E^2)
    |Matrix.trace ((B+E)^4)-Matrix.trace (B^4)| ≤
      4*|Matrix.trace (B^3*E)|+6*K+4*Real.sqrt (K*J)+J := by
  intro K J
  obtain ⟨hK,hJ⟩ := two_side_trace_Gram_identifications B E hB hE
  have hAlt : |Matrix.trace (B*E*B*E)|≤K := by
    rw [show B*E*B*E=(B*E)*(B*E) by simp only [mul_assoc]]
    have h := two_side_trace_mul_cs (B*E) (B*E)
    simpa only [K,←sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (two_side_frobsq_nonneg _)] using h
  have hCube : |Matrix.trace (B*E^3)|≤Real.sqrt (K*J) := by
    rw [show B*E^3=(B*E)*(E^2) by noncomm_ring]
    exact two_side_trace_mul_cs _ _
  rw [two_side_trace_four_expansion,←hK,←hJ]
  change |4*Matrix.trace (B^3*E)+4*K+2*Matrix.trace (B*E*B*E)+
    4*Matrix.trace (B*E^3)+J|≤_
  have hsum (a b c d e : ℝ) :
      |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
    have habc := (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
    have habcd := (abs_add_le (a + b + c) d).trans (add_le_add habc le_rfl)
    exact (abs_add_le (a + b + c + d) e).trans (add_le_add habcd le_rfl)
  refine (hsum _ _ _ _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤4 by norm_num),
    abs_of_nonneg (show (0:ℝ)≤2 by norm_num),
    abs_of_nonneg (show 0≤K from two_side_frobsq_nonneg _),
    abs_of_nonneg (show 0≤J from two_side_frobsq_nonneg _)]
  have alt := mul_le_mul_of_nonneg_left hAlt (show (0:ℝ)≤2 by norm_num)
  have cube := mul_le_mul_of_nonneg_left hCube (show (0:ℝ)≤4 by norm_num)
  linarith only [alt,cube]

theorem two_side_trace_is_walk4 (B : Matrix I I ℝ) : Matrix.trace (B^4)=walk4 B := by
  rw [show B^4=B*(B*(B*B)) by noncomm_ring]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum,walk4,cycleWeight,mul_assoc]

theorem two_side_trace_signedC4_repeat_exact (B : Matrix I I ℝ)
    (hZ : ∀ u,B u u=0) (hS : ∀ u v,B u v=B v u) :
    8*signedC4 B=Matrix.trace (B^4)-
      2*(∑ u,(∑ v,(B u v)^2)^2)+(∑ u,∑ v,(B u v)^4) := by
  rw [two_side_trace_is_walk4,walk4_eq_signedC4 B hZ hS]
  ring

#print axioms two_side_trace_four_common_bound
#print axioms two_side_trace_signedC4_repeat_exact
end
end JSP960.TrueFourCycle
