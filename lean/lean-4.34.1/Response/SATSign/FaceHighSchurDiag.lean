module

public import Response.SATSign.FaceHighTwoPivot
@[expose] public section

namespace Response.SATSign
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem finiteWeighted_rows (S : Finset ι) (B : ι→ι→ℝ) (w x c : ι→ℝ)
    (hw : ∀ i∈S,0<w i) (hB : ∀ i∈S,∀ j∈S,0≤B i j)
    (hSym : ∀ i j,B i j=B j i)
    (hRow : ∀ i∈S,(∑ j∈S,B i j*w j)≤c i*w i) :
    (∑ i∈S,∑ j∈S,B i j*x i*x j)≤∑ i∈S,c i*(x i)^2 := by
  let C (i j : ι) := B i j*w i*w j
  let v (i : ι) := x i/w i
  have hC (i j : ι) : C i j=C j i := by unfold C; rw [hSym i j]; ring
  have hp (i j : ι) (hi : i∈S) (hj : j∈S) :
      2*(C i j*v i*v j)≤C i j*(v i)^2+C i j*(v j)^2 := by
    have h : 0≤C i j:=mul_nonneg (mul_nonneg (hB i hi j hj) (hw i hi).le) (hw j hj).le
    have hp := mul_nonneg h (sq_nonneg (v i-v j))
    linarith only [show C i j*(v i-v j)^2=C i j*(v i)^2+C i j*(v j)^2-2*(C i j*v i*v j) by ring,hp]
  have hL := sum_le_sum (s:=S) fun i hi=>sum_le_sum (s:=S) fun j hj=>hp i j hi hj
  simp_rw [←mul_sum,sum_add_distrib] at hL
  have hSwap : (∑ i∈S,∑ j∈S,C i j*(v j)^2)=∑ i∈S,∑ j∈S,C i j*(v i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw [hC i j]
  rw [hSwap] at hL
  have hEq : (∑ i∈S,∑ j∈S,C i j*v i*v j) = ∑ i∈S,∑ j∈S,B i j*x i*x j := by
    exact sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>by
      unfold C v
      field_simp [(hw i hi).ne',(hw j hj).ne']
  rw [hEq] at hL
  refine (show (∑ i∈S,∑ j∈S,B i j*x i*x j)≤∑ i∈S,∑ j∈S,C i j*(v i)^2 from by linarith only [hL]).trans ?_
  apply sum_le_sum
  intro i hi
  rw [←sum_mul]
  have hR : (∑ j∈S,C i j)≤c i*(w i)^2 := by
    have e : (∑ j∈S,C i j)=w i*(∑ j∈S,B i j*w j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _=>by unfold C; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left (hRow i hi) (hw i hi).le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hR (sq_nonneg _)).trans_eq (by unfold v; field_simp [(hw i hi).ne'])

/-- Sufficient row test for a positive lower margin on the residual
coordinates. An extra positive Gram term need not enter the row test. -/
theorem highSchur_diagonal {A : ι→ι→ℝ} (hA : ∀ i j,A i j=A j i)
    (S : Finset ι) (w D W u : ι→ℝ) {δ G : ℝ}
    (hG : 0≤G) (hw : ∀ i∈S,0<w i) (hu : ∀ i∉S,u i=0)
    (hRow : ∀ i∈S,(∑ j∈S,(if i=j then 0 else |A i j|)*w j)
      ≤(D i-A i i-δ/W i)*w i) :
    δ*(∑ i,u i^2/W i)≤(∑ i,D i*u i^2)-bilinearRows A u u+G := by
  let B : ι→ι→ℝ := fun i j=>if i=j then 0 else |A i j|
  have hB (i j : ι) : 0≤B i j := by unfold B; split_ifs <;> positivity
  have hSym (i j : ι) : B i j=B j i := by
    unfold B
    by_cases h : i=j
    · subst i; simp
    · simp [h,Ne.symm h,hA i j]
  have hR := finiteWeighted_rows S B w (fun i=>|u i|) (fun i=>D i-A i i-δ/W i) hw (fun i _ j _=>hB i j) hSym hRow
  have hSupport (a : ι→ℝ) (ha : ∀ i∉S,a i=0) : (∑ i,a i)=∑ i∈S,a i :=
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi=>ha i hi)).symm
  have hBilin : bilinearRows A u u≤(∑ i∈S,A i i*u i^2)+∑ i∈S,∑ j∈S,B i j * |u i| * |u j| := by
    unfold bilinearRows
    rw [hSupport _ (fun i hi=>by simp [hu i hi])]
    have hS (i : ι) : (∑ j,A i j*u i*u j)=∑ j∈S,A i j*u i*u j :=
      hSupport _ (fun j hj=>by simp [hu j hj])
    simp only [hS]
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have he : (∑ j∈S, if i=j then A i i*u i^2 else 0)=A i i*u i^2 := by simp [hi,eq_comm]
    rw [←he,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases h : i=j
    · subst j
      simp [B,pow_two,mul_assoc]
    · have hBound := le_abs_self (A i j*u i*u j)
      simpa only [B,if_neg h,zero_add,abs_mul] using hBound
  have hR' : (∑ i∈S,∑ j∈S,B i j * |u i| * |u j|)≤∑ i∈S,(D i-A i i-δ/W i)*u i^2 := by
    simpa only [sq_abs] using hR
  have hE : ((∑ i∈S,A i i*u i^2)+(∑ i∈S,(D i-A i i-δ/W i)*u i^2)) =
      (∑ i,D i*u i^2)-δ*(∑ i,u i^2/W i) := by
    rw [hSupport (fun i=>D i*u i^2) (fun i hi=>by simp [hu i hi]),
      hSupport (fun i=>u i^2/W i) (fun i hi=>by simp [hu i hi]),
      mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _=>by ring
  linarith only [hBilin,hR',hE,hG]

#print axioms highSchur_diagonal
end Response.SATSign
