module

public import TrueFourCycleSameMOrdinaryPhysicalGradient
@[expose] public section

/-! Source-only. The local bracket cost uses only pre-state physical
rows and the exact same-support edit. No next-state good event. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordinary_distinct_gradient_budget (A S : V→V→ℝ)
    (hA : ∀ i j,|A i j|≤S i j) (R K : ℝ) (hK : 0≤K)
    (hRow : ∀ i,∑ j,S i j≤R)
    (hOff : ∀ i j,i≠j → ∑ k,S i k*S k j≤K) (a b : V) :
    |signedGradient A a b|≤R*K := by
  have hS (i j : V) : 0≤S i j := (abs_nonneg _).trans (hA i j)
  unfold signedGradient
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hAt (i : V) :
      |∑ j,if i≠a ∧ i≠b ∧ j≠a ∧ j≠b ∧ i≠j then A a i*A i j*A j b else 0|
        ≤S a i*K := by
    by_cases hi : i=b
    · simp only [hi,ne_eq,not_true_eq_false,false_and,and_false,ite_false,sum_const_zero,abs_zero]
      exact mul_nonneg (hS a b) hK
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j,S a i*(S i j*S j b) := by
          apply sum_le_sum
          intro j _
          split
          · simp only [abs_mul]
            rw [mul_assoc]
            exact mul_le_mul (hA a i)
              (mul_le_mul (hA i j) (hA j b) (abs_nonneg _) (hS i j))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS a i)
          · rw [abs_zero]
            exact mul_nonneg (hS a i) (mul_nonneg (hS i j) (hS j b))
        _ ≤ _ := by
          rw [←mul_sum]
          exact mul_le_mul_of_nonneg_left (hOff i b hi) (hS a i)
  calc
    _ ≤ ∑ i,S a i*K := sum_le_sum (fun i _=>hAt i)
    _ ≤ R*K := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (hRow a) hK

theorem ordinary_distinct_c4_jump_budget (A B S : V→V→ℝ)
    (hA : ∀ i j,|A i j|≤S i j) (hB : ∀ i j,|B i j|≤S i j)
    (hDiag : ∀ i,B i i-A i i=0) (hSym : ∀ i j,B i j-A i j=B j i-A j i)
    (R K : ℝ) (_hR : 0≤R) (hK : 0≤K)
    (hRow : ∀ i,∑ j,S i j≤R)
    (hOff : ∀ i j,i≠j → ∑ k,S i k*S k j≤K)
    (hPair : ∀ a b c d,S b c*S d a≤K) :
    let E := fun a b=>B a b-A a b
    let L := ordinaryEdgeMass (fun a b=>|E a b|)
    |signedC4 B-signedC4 A|≤(1/2:ℝ)*R*K*L+(3/4:ℝ)*K*L^2 := by
  intro E L
  let g (i j : V) := signedGradient A i j
  let W := ∑ i,∑ j,g i j*E i j
  have hG (i j : V) : |g i j|≤R*K := ordinary_distinct_gradient_budget A S hA R K hK hRow hOff i j
  have hW : |W|≤R*K*L := by
    unfold W
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i,∑ j,(R*K)*|E i j| := by
        apply sum_le_sum
        intro i _
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hG i j) (abs_nonneg _)
      _ = R*K*L := by simp only [mul_sum,L,ordinaryEdgeMass]
  have hLin : |(1/2:ℝ)*W|≤(1/2:ℝ)*(R*K*L) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact mul_le_mul_of_nonneg_left hW (by norm_num)
  have hT := ordinaryC4_distinct_Taylor A B S hA hB hDiag hSym K hK (fun i j hj=>hOff j i hj.symm) hPair
  have hT' : |signedC4 B-signedC4 A-(1/2:ℝ)*W|≤(3/4:ℝ)*K*L^2 := hT
  have hTriangle : |signedC4 B-signedC4 A|≤
      |signedC4 B-signedC4 A-(1/2:ℝ)*W|+|(1/2:ℝ)*W| := by
    convert abs_add_le (signedC4 B-signedC4 A-(1/2:ℝ)*W) ((1/2:ℝ)*W) using 1
    ring
  have hSum := hTriangle.trans (add_le_add hT' hLin)
  linarith only [hSum]

omit [DecidableEq V] in
/-- Row expansion for the exact absolute majorant a·adjacency+q. -/
theorem ordinary_supported_envelope_rows (W : V→V→ℝ) (a q d h : ℝ)
    (ha : 0≤a) (hq : 0≤q) (hW : ∀ i j,0≤W i j ∧ W i j≤1)
    (hSym : ∀ i j,W i j=W j i) (hRow : ∀ i,∑ j,W i j≤d)
    (hCode : ∀ i j,i≠j → ∑ k,W i k*W k j≤h) :
    let S := fun i j=>a*W i j+q
    (∀ i,∑ j,S i j≤a*d+Fintype.card V*q) ∧
    (∀ i j,i≠j → ∑ k,S i k*S k j≤a^2*h+2*a*q*d+Fintype.card V*q^2) ∧
    (∀ i j k l,S j k*S l i≤(a+q)^2) := by
  intro S
  refine ⟨?_,?_,?_⟩
  · intro i
    change (∑ j, (a*W i j+q))≤_
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hRow i) ha) _
  · intro i j hij
    have hCol : (∑ k,W k j)≤d := by simpa only [hSym j] using hRow j
    have hPt (k : V) :
        S i k*S k j=a^2*(W i k*W k j)+a*q*W i k+a*q*W k j+q^2 := by
      unfold S
      ring
    simp_rw [hPt,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ]
    have h1 := mul_le_mul_of_nonneg_left (hCode i j hij) (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left (hRow i) (mul_nonneg ha hq)
    have h3 := mul_le_mul_of_nonneg_left hCol (mul_nonneg ha hq)
    linarith only [h1,h2,h3]
  · intro i j k l
    have hb (u v : V) : S u v≤a+q := by
      exact add_le_add_left (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW u v).2 ha) q
    have hP (u v : V) : 0≤S u v := add_nonneg (mul_nonneg ha (hW u v).1) hq
    rw [pow_two]
    exact mul_le_mul (hb j k) (hb l i) (hP _ _) (add_nonneg ha hq)

#print axioms ordinary_distinct_c4_jump_budget
#print axioms ordinary_supported_envelope_rows
end
end JSP960.TrueFourCycle
