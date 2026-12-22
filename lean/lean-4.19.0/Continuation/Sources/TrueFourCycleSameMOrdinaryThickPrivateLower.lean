module

public import TrueFourCycleSameMOrdinaryThickGram
public import TrueFourCycleEffectiveProxySignedCycleOneSided
@[expose] public section

/-! Source-only lower thick calibration. Only the linear term pays the
restricted Gram. The already strict one-sided fourth-trace convexity
pays the quadratic repeated-row ledger, avoiding an unused two-sided
higher-order estimate. -/
namespace JSP960.TrueFourCycle
open Finset Real Matrix JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators Matrix
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinaryThickCube (A : V→V→ℝ) (i j : V) : ℝ :=
  ∑ a,A i a*signedSquare A a j

theorem ordinary_thick_gradient_repeat (A : V→V→ℝ)
    (hDiag : ∀ i,A i i=0) (i j : V) (t D : ℝ) (ht : 0≤t) (_hD : 0≤D)
    (hEntry : ∀ a b,|A a b|≤t) (hSq : ∀ a,|signedSquare A a a|≤D) :
    |signedGradient A i j-ordinaryThickCube A i j|≤t*(2*D+t^2) := by
  rw [signedGradient_formula A i j hDiag]
  change |ordinaryThickCube A i j-A i j*(signedSquare A i i+signedSquare A j j-A j i*A i j)-
      ordinaryThickCube A i j|≤_
  rw [show ordinaryThickCube A i j-A i j*(signedSquare A i i+signedSquare A j j-A j i*A i j)-
      ordinaryThickCube A i j = -(A i j*(signedSquare A i i+signedSquare A j j-A j i*A i j)) by ring,
    abs_neg,abs_mul]
  have hSign : |A j i*A i j|≤t^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hEntry j i) (hEntry i j) (abs_nonneg _) ht
  have hAbs : |signedSquare A i i+signedSquare A j j-A j i*A i j|≤2*D+t^2 := by
    refine (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (hSq i) (hSq j))) hSign).trans_eq ?_)
    ring
  exact mul_le_mul (hEntry i j) hAbs (abs_nonneg _) ht

theorem ordinary_thick_supported_tangent (A E : V→V→ℝ) (U : V→Finset V)
    (hSym : ∀ i j,A i j=A j i) (hDiag : ∀ i,A i i=0)
    (hSupp : ∀ v i,i∉U v → E i v=0)
    (R D t F M L : ℝ) (hR0 : 0≤R) (hD0 : 0≤D) (ht0 : 0≤t) (hF0 : 0≤F) (hM0 : 0≤M)
    (hR : ∀ v i,i∈U v → (∑ j∈U v,|signedSquare A i j|)≤R)
    (hD : ∀ i,|signedSquare A i i|≤D) (ht : ∀ i j,|A i j|≤t)
    (hF : (∑ v,∑ i,(signedSquare A i v)^2)≤F)
    (hM : (∑ v,∑ i,(E i v)^2)≤M)
    (hL : (∑ v,∑ i,|E i v|)≤L) :
    |∑ i,∑ v,signedGradient A i v*E i v|≤√M*√(R*F)+t*(2*D+t^2)*L := by
  let X := (univ : Finset V).sigma U
  let g (z : Σ _ : V,V) := ordinaryThickCube A z.2 z.1
  let e (z : Σ _ : V,V) := E z.2 z.1
  have hXs : ∑ i,∑ v,ordinaryThickCube A i v*E i v = ∑ z∈X,g z*e z := by
    rw [Finset.sum_comm]
    unfold X
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro v _
    symm
    exact Finset.sum_subset (Finset.subset_univ (U v)) (fun i _ hi => by
      change ordinaryThickCube A i v * E i v = 0
      rw [hSupp v i hi,mul_zero])
  have hCube : (∑ z∈X,g z^2)≤R*F := by
    unfold X
    rw [Finset.sum_sigma]
    exact (ordinary_occupied_cube_sq A U hSym hR0 hR).trans (mul_le_mul_of_nonneg_left hF hR0)
  have hE : (∑ z∈X,e z^2)≤M := by
    refine le_trans ?_ hM
    unfold X
    rw [Finset.sum_sigma]
    exact sum_le_sum fun v _=>sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have hGram : |∑ i,∑ v,ordinaryThickCube A i v*E i v|≤√M*√(R*F) := by
    rw [hXs,←Real.sqrt_mul hM0]
    apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg hM0 (mul_nonneg hR0 hF0))).mpr
    rw [sq_abs]
    have H := sum_mul_sq_le_sq_mul_sq X g e
    exact H.trans ((mul_le_mul hCube hE (sum_nonneg (fun _ _=>sq_nonneg _))
      (mul_nonneg hR0 hF0)).trans_eq (mul_comm (R*F) M))
  let Q := t*(2*D+t^2)
  have hQ : 0≤Q := by unfold Q; positivity
  have hRepeat : |∑ i,∑ v,(signedGradient A i v-ordinaryThickCube A i v)*E i v|≤Q*L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i,∑ v,Q*|E i v| := by
        apply sum_le_sum
        intro i _
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun v _=>?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ordinary_thick_gradient_repeat A hDiag i v t D ht0 hD0 ht hD) (abs_nonneg _)
      _ = Q*(∑ i,∑ v,|E i v|) := by simp only [mul_sum]
      _ ≤ Q*L := by rw [Finset.sum_comm]; exact mul_le_mul_of_nonneg_left hL hQ
  have hEq : (∑ i,∑ v,signedGradient A i v*E i v) =
      (∑ i,∑ v,ordinaryThickCube A i v*E i v) +
      (∑ i,∑ v,(signedGradient A i v-ordinaryThickCube A i v)*E i v) := by
    simp only [←sum_add_distrib]
    exact sum_congr rfl (fun i _=>sum_congr rfl (fun v _=>by ring))
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add hGram hRepeat)

theorem ordinary_thick_weighted_lower_from_gram (A E : Matrix V V ℝ) (U : V→Finset V)
    (hSym : ∀ i j,A i j=A j i) (hSymE : ∀ i j,E i j=E j i)
    (hDiag : ∀ i,A i i=0) (hDiagE : ∀ i,E i i=0)
    (hSupp : ∀ v i,i∉U v → E i v=0)
    (R D t F M L R' : ℝ) (hR0 : 0≤R) (hD0 : 0≤D) (ht0 : 0≤t) (hF0 : 0≤F)
    (hM0 : 0≤M) (hR0' : 0≤R')
    (hR : ∀ v i,i∈U v → (∑ j∈U v,|signedSquare A i j|)≤R)
    (hD : ∀ i,|signedSquare A i i|≤D) (ht : ∀ i j,|A i j|≤t)
    (hF : (∑ v,∑ i,(signedSquare A i v)^2)≤F)
    (hM : (∑ v,∑ i,(E i v)^2)≤M) (hL : (∑ v,∑ i,|E i v|)≤L)
    (hA : ∀ i,effectiveProxyRowSquare (A i)≤R')
    (hAE : ∀ i,effectiveProxyRowSquare ((A+E) i)≤R') :
    signedC4 (A+E) ≥ signedC4 A -
      ((1/2:ℝ)*(√M*√(R*F)+t*(2*D+t^2)*L)+(3/2:ℝ)*R'*M) := by
  have hG := ordinary_thick_supported_tangent A E U hSym hDiag hSupp R D t F M L
    hR0 hD0 ht0 hF0 hM0 hR hD ht hF hM hL
  have hC := effective_proxy_signed_cycle_one_sided A E hSym hSymE hDiag hDiagE hA hAE
  have hME : (∑ i,effectiveProxyRowSquare (E i))≤M := by
    unfold effectiveProxyRowSquare
    rw [Finset.sum_comm]
    exact hM
  linarith only [hC,neg_abs_le (∑ i,∑ v,signedGradient A i v*E i v),hG,
    mul_le_mul_of_nonneg_left hME hR0']

#print axioms ordinary_thick_supported_tangent
#print axioms ordinary_thick_weighted_lower_from_gram
end
end JSP960.TrueFourCycle
