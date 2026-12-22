module

public import TrueFourCyclePrefixSignedGradientCentered
@[expose] public section

/-! Source-only finite dual Gram proof, restricted to genuine occupied
outputs BEFORE applying the bound (no unrestricted spectral norm). -/
namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

def ordinaryRowGram {I V : Type*} [Fintype V] (B : I→V→ℝ) (i j : I) : ℝ :=
  ∑ x,B i x*B j x

theorem ordinary_row_gram_symmetric {I V : Type*} [Fintype V]
    (B : I→V→ℝ) (i j : I) :
    ordinaryRowGram B i j=ordinaryRowGram B j i :=
  sum_congr rfl (fun x _=>mul_comm (B i x) (B j x))

theorem ordinary_restricted_gram_quadratic {I V : Type*} [Fintype V]
    (U : Finset I) (B : I→V→ℝ) (y : I→ℝ) {R : ℝ}
    (hR : ∀ i∈U,(∑ j∈U,|ordinaryRowGram B i j|)≤R) :
    (∑ i∈U,∑ j∈U,y i*y j*ordinaryRowGram B i j)≤R*(∑ i∈U,y i^2) := by
  let K (i j : I) := |ordinaryRowGram B i j|
  have hSym (i j : I) : K i j=K j i := congrArg abs (ordinary_row_gram_symmetric B i j)
  have hPoint (i j : I) : y i*y j*ordinaryRowGram B i j≤(y i^2*K i j+y j^2*K i j)/2 := by
    have h : |y i*y j|≤(y i^2+y j^2)/2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|y i|-|y j|),sq_abs (y i),sq_abs (y j)]
    calc
      _ ≤ |y i*y j*ordinaryRowGram B i j| := le_abs_self _
      _ = |y i*y j| * K i j := abs_mul _ _
      _ ≤ ((y i^2+y j^2)/2)*K i j := mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by ring
  have hSwap :
      (∑ i∈U,∑ j∈U,y j^2*K i j)=(∑ i∈U,∑ j∈U,y i^2*K i j) := by
    calc
      _ = ∑ j∈U,∑ i∈U,y j^2*K i j := sum_comm
      _ = _ := sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>by rw [hSym j i]))
  have hBound : (∑ i∈U,∑ j∈U,y i^2*K i j)≤∑ i∈U,y i^2*R := by
    simp only [←mul_sum]
    exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hR i hi) (sq_nonneg _)
  calc
    _ ≤ ∑ i∈U,∑ j∈U,(y i^2*K i j+y j^2*K i j)/2 :=
      sum_le_sum (fun i _=>sum_le_sum (fun j _=>hPoint i j))
    _ = ∑ i∈U,∑ j∈U,y i^2*K i j := by
      simp only [←sum_div,sum_add_distrib,hSwap]
      ring
    _ ≤ R*(∑ i∈U,y i^2) := hBound.trans_eq (by rw [←sum_mul,mul_comm])

theorem ordinary_restricted_gram_dual {I V : Type*} [Fintype V]
    (U : Finset I) (B : I→V→ℝ) (x : V→ℝ) {R : ℝ}
    (hR0 : 0≤R) (hR : ∀ i∈U,(∑ j∈U,|ordinaryRowGram B i j|)≤R) :
    (∑ i∈U,(∑ a,B i a*x a)^2)≤R*(∑ a,(x a)^2) := by
  let y (i : I) := ∑ a,B i a*x a
  let z (a : V) := ∑ i∈U,y i*B i a
  let E := ∑ i∈U,(y i)^2
  let M := ∑ a,(x a)^2
  have hM : 0≤M := sum_nonneg (fun _ _=>sq_nonneg _)
  have hE : 0≤E := sum_nonneg (fun _ _=>sq_nonneg _)
  have hZ : (∑ a,(z a)^2)≤R*E := by
    have hQuad := ordinary_restricted_gram_quadratic U B y hR
    unfold E at *
    refine (show (∑ a,(z a)^2)=(∑ i∈U,∑ j∈U,y i*y j*ordinaryRowGram B i j) from ?_).le.trans hQuad
    have hPt (a : V) : (z a)^2=∑ i∈U,∑ j∈U,y i*y j*(B i a*B j a) := by
      unfold z
      rw [pow_two,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun j _=>by ring)
    simp_rw [hPt]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [ordinaryRowGram,Finset.mul_sum]
  have hPair : (∑ a,x a*z a)=E := by
    unfold E z
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    unfold y
    rw [pow_two,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    ring
  have hCS := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) x z
  rw [hPair] at hCS
  have hFlow : E^2≤M*(R*E) := hCS.trans (mul_le_mul_of_nonneg_left hZ hM)
  change E≤R*M
  by_cases h : E=0
  · simpa only [h] using mul_nonneg hR0 hM
  · have hPos : 0<E := lt_of_le_of_ne hE (Ne.symm h)
    apply (mul_le_mul_iff_left₀ hPos).mp
    convert hFlow using 1 <;> ring

theorem ordinary_occupied_cube_sq {V : Type*} [Fintype V]
    (A : V→V→ℝ) (U : V→Finset V) (hA : ∀ i j,A i j=A j i)
    {R : ℝ} (hR0 : 0≤R)
    (hR : ∀ v i, i∈U v → (∑ j∈U v,|signedSquare A i j|)≤R) :
    (∑ v,∑ i∈U v,(∑ a,A i a*signedSquare A a v)^2)≤
      R*(∑ v,∑ a,(signedSquare A a v)^2) := by
  have hEq (i j : V) : ordinaryRowGram A i j=signedSquare A i j := by
    unfold ordinaryRowGram signedSquare
    exact sum_congr rfl (fun a _=>by rw [hA j a])
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  exact ordinary_restricted_gram_dual (U v) A (fun a=>signedSquare A a v) hR0
    (fun i hi=>by simpa only [hEq] using hR v i hi)

#print axioms ordinary_restricted_gram_quadratic
#print axioms ordinary_restricted_gram_dual
#print axioms ordinary_occupied_cube_sq
end
end JSP960.TrueFourCycle
