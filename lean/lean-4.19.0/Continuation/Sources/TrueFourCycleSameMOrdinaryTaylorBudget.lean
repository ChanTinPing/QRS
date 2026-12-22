module

public import TrueFourCycleSameMOrdinaryTaylorAlgebra
@[expose] public section

/-! Source-only. Adjacent marked edges leave a genuinely off-diagonal
two-step kernel. Opposite marked edges leave just two scalar letters. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinaryEdgeMass (D : V → V → ℝ) : ℝ := ∑ a,∑ b,D a b

theorem ordinary_adjacent_pair_charge (D S : V → V → ℝ)
    (hD : ∀ a b,0≤D a b) (hS : ∀ a b,0≤S a b)
    (K : ℝ) (hK : 0≤K)
    (hOff : ∀ a c,a≠c → ∑ d,S c d*S d a ≤ K) :
    cycleFold (ordinaryC4PairAdjacent D S)≤K*(ordinaryEdgeMass D)^2 := by
  let M := ordinaryEdgeMass D
  have hRow (b : V) : (∑ c,D b c)≤M :=
    Finset.single_le_sum (fun a (_ : a∈(Finset.univ : Finset V))=>
      sum_nonneg (fun c _=>hD a c)) (mem_univ b)
  have hChain (a b c : V) :
      (∑ d,if distinctCycle a b c d then ordinaryC4PairAdjacent D S a b c d else 0) ≤
        D a b*D b c*K := by
    by_cases h : a=c
    · have hz (d : V) : ¬ distinctCycle a b c d := fun hd=>hd.2.1 h
      simp only [hz,ite_false,sum_const_zero]
      exact mul_nonneg (mul_nonneg (hD a b) (hD b c)) hK
    · calc
        _ ≤ ∑ d,D a b*D b c*(S c d*S d a) := by
          apply sum_le_sum
          intro d _
          split
          · rfl
          · exact mul_nonneg (mul_nonneg (hD a b) (hD b c)) (mul_nonneg (hS c d) (hS d a))
        _ ≤ D a b*D b c*K := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hOff a c h) (mul_nonneg (hD a b) (hD b c))
  calc
    _ ≤ ∑ a,∑ b,∑ c,D a b*D b c*K := by
      unfold cycleFold
      exact sum_le_sum fun a _=>sum_le_sum fun b _=>sum_le_sum fun c _=>hChain a b c
    _ = ∑ a,∑ b,D a b*((∑ c,D b c)*K) := by simp only [sum_mul,mul_sum,mul_assoc]
    _ ≤ ∑ a,∑ b,D a b*(M*K) := by
      exact sum_le_sum fun a _=>sum_le_sum fun b _=>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRow b) hK) (hD a b)
    _ = _ := by
      simp only [←sum_mul]
      change M*(M*K)=K*M^2
      ring

theorem ordinary_opposite_pair_charge (D S : V → V → ℝ)
    (hD : ∀ a b,0≤D a b) (_hS : ∀ a b,0≤S a b)
    (K : ℝ) (hK : 0≤K)
    (hPair : ∀ a b c d,S b c*S d a≤K) :
    cycleFold (ordinaryC4PairOpposite D S)≤K*(ordinaryEdgeMass D)^2 := by
  unfold cycleFold
  calc
    _ ≤ ∑ a,∑ b,∑ c,∑ d,D a b*D c d*K := by
      refine sum_le_sum fun a _=>sum_le_sum fun b _=>sum_le_sum fun c _=>sum_le_sum fun d _=>?_
      split
      · exact mul_le_mul_of_nonneg_left (hPair a b c d) (mul_nonneg (hD a b) (hD c d))
      · exact mul_nonneg (mul_nonneg (hD a b) (hD c d)) hK
    _ = _ := by
      simp only [←sum_mul,←mul_sum,ordinaryEdgeMass,pow_two]
      ring

/-- True Taylor residual, normalized as C4 rather than ordered walks. -/
theorem ordinaryC4_distinct_Taylor (A B S : V → V → ℝ)
    (hA : ∀ i j, |A i j|≤S i j) (hB : ∀ i j, |B i j|≤S i j)
    (hDiag : ∀ i,B i i-A i i=0) (hSym : ∀ i j,B i j-A i j=B j i-A j i)
    (K : ℝ) (hK : 0≤K)
    (hOff : ∀ a c,a≠c → ∑ d,S c d*S d a ≤ K)
    (hPair : ∀ a b c d,S b c*S d a≤K) :
    let E := fun i j=>B i j-A i j
    let L := ordinaryEdgeMass (fun i j=>|E i j|)
    |signedC4 B-signedC4 A-(1/2:ℝ)*(∑ a,∑ b,signedGradient A a b * E a b)|≤
      (3/4:ℝ)*K*L^2 := by
  intro E L
  let D (i j : V) := |E i j|
  have hS (i j : V) : 0≤S i j := (abs_nonneg _).trans (hA i j)
  have hD (i j : V) : 0≤D i j := abs_nonneg _
  have hAdj := ordinary_adjacent_pair_charge D S hD hS K hK hOff
  have hOpp := ordinary_opposite_pair_charge D S hD hS K hK hPair
  have hFold := ordinaryC4_signed_fold A B S hA hB hDiag
  dsimp only at hFold
  have hRotate :
      (∑ a,∑ b,E a b*signedGradient A b a) =
      ∑ a,∑ b,signedGradient A a b*E a b := by
    calc
      _ = ∑ b,∑ a,E a b*signedGradient A b a := sum_comm
      _ = _ := sum_congr rfl fun a _=>sum_congr rfl fun b _=>by
        rw [show E b a = E a b from hSym b a,mul_comm]
  change |8*(signedC4 B-signedC4 A)-4*(∑ a,∑ b,E a b*signedGradient A b a)| ≤
      4*cycleFold (ordinaryC4PairAdjacent D S)+2*cycleFold (ordinaryC4PairOpposite D S) at hFold
  rw [hRotate,show 8*(signedC4 B-signedC4 A)-4*(∑ a,∑ b,signedGradient A a b*E a b) =
      8*(signedC4 B-signedC4 A-(1/2:ℝ)*(∑ a,∑ b,signedGradient A a b*E a b)) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)] at hFold
  change cycleFold (ordinaryC4PairAdjacent D S)≤K*L^2 at hAdj
  change cycleFold (ordinaryC4PairOpposite D S)≤K*L^2 at hOpp
  linarith only [hFold,hAdj,hOpp]

#print axioms ordinary_adjacent_pair_charge
#print axioms ordinary_opposite_pair_charge
#print axioms ordinaryC4_distinct_Taylor
end
end JSP960.TrueFourCycle
