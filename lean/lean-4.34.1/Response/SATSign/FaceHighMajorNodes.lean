module

public import Response.SATSign.FaceHighMajorRound
@[expose] public section

namespace Response.SATSign
open Set Finset
open WarningGrid (ratio_ceil)

def majorantV (m U i : ℕ) : ℕ := (i*U+(m+i)-1)/(m+i)

/-- A finite integer inner mesh. Coefficients all share the same scale U.
The second-order chord error is included analytically, not as samples. -/
theorem majorantInner_grid {ι : Type*} (I : Finset ι) (q d : ι→ℕ)
    {m U C K : ℕ} (hm : 0<m) (hU : 0<U)
    (hK : ∀ i≤m,C*majorantV m U i+∑ j∈I,q j*majorantInnerHi U m i (d j)≤K)
    {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    highMesh ((C:ℝ)/U) (fun j=>(q j:ℝ)/U) d I v≤
     (K:ℝ)/(U:ℝ)^2+(((C:ℝ)+∑ j∈I,(q j:ℝ)*d j)/U)/(4*(m:ℝ)^2) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hU' : 0<(U:ℝ) := by exact_mod_cast hU
  have H := highMesh_uniform m hm I (fun j=>(q j:ℝ)/U) d
    (A:=(C:ℝ)/U) (T:=(K:ℝ)/(U:ℝ)^2) (by positivity) (fun j _=>by positivity) hv
  have hG (i : ℕ) (hi : i≤m) :
      highMesh ((C:ℝ)/U) (fun j=>(q j:ℝ)/U) d I ((i:ℝ)/m)≤(K:ℝ)/(U:ℝ)^2 := by
    have hV := ratio_ceil (n:=i*U) (k:=m+i) (Nat.add_pos_left hm _)
    have hc : ((i:ℝ)/m)/(1+(i:ℝ)/m)≤(majorantV m U i:ℝ)/U := by
      apply (le_div_iff₀ hU').2
      have he : ((i:ℝ)/m)/(1+(i:ℝ)/m)*(U:ℝ)=(↑(i*U):ℝ)/(↑(m+i):ℝ) := by
        push_cast
        have hpos : 0<(m:ℝ)+(i:ℝ) := by positivity
        field_simp [hm'.ne',hpos.ne']
      rw [he]
      exact hV
    unfold highMesh
    refine (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (majorantInner_le hU hm hi (d j)) (by positivity))).trans ?_
    have he : (C:ℝ)/(U:ℝ)*((majorantV m U i:ℝ)/U)+
      ∑ j∈I,(q j:ℝ)/U*((majorantInnerHi U m i (d j):ℝ)/U)=
      ((C*majorantV m U i+∑ j∈I,q j*majorantInnerHi U m i (d j):ℕ):ℝ)/(U:ℝ)^2 := by
      push_cast
      rw [add_div,Finset.sum_div]
      congr 1
      · ring
      · exact sum_congr rfl fun _ _=>by ring
    rw [he]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hK i hi) (sq_nonneg _)
  have hE : (C:ℝ)/U+(∑ j∈I,(q j:ℝ)/U*(d j:ℝ))=
      ((C:ℝ)+(∑ j∈I,(q j:ℝ)*(d j:ℝ)))/U := by
    rw [add_div,Finset.sum_div]
    congr 1
    exact sum_congr rfl fun _ _=>by ring
  have HQ := H hG
  rwa [hE] at HQ

/-- A coefficient audit can sum over the shifted powers before incurring
the inner interpolation cost, as in the integer majorant. -/
theorem majorant_row_group {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (J : Finset κ)
    (g : ι→ℝ) (t : ι→ℕ) (row : ι→κ) (D : κ→ℕ) (price : κ→ℝ)
    (hrow : ∀ i∈I,row i∈J) {R z v A : ℝ}
    (_hz : z∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (hA : highPressure R z≤A)
    (hGroup : ∀ j∈J,(∑ i∈I.filter (fun i=>row i=j),max (g i) 0*z^(t i))≤price j) :
    highMesh (highPressure R z) (fun i=>max (g i) 0*z^(t i)) (D∘row) I v≤highMesh A price D J v := by
  classical
  have hv' : 0≤1-v^2 := sub_nonneg.2 (pow_le_one₀ hv.1 hv.2)
  have he : (∑ i∈I,max (g i) 0*z^t i*(1-v^2)^(D (row i)))=
      ∑ j∈J,(∑ i∈I.filter (fun i=>row i=j),max (g i) 0*z^(t i))*(1-v^2)^(D j) := by
    have hp : (∑ j∈J,(∑ i∈I.filter (fun i=>row i=j),max (g i) 0*z^(t i))*(1-v^2)^(D j)) =
        ∑ j∈J,∑ i∈I,if row i=j then max (g i) 0*z^(t i)*(1-v^2)^(D j) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [sum_mul,Finset.sum_filter]
    rw [hp,sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem (row i) (hrow i hi)]
    · simp
    · intro j _ h
      exact ite_eq_right (Ne.symm h)
  have hM := sum_le_sum (s:=J) (fun j hj=>mul_le_mul_of_nonneg_right (hGroup j hj) (pow_nonneg hv' (D j)))
  have hP := mul_le_mul_of_nonneg_right hA (show 0≤v/(1+v) by have := hv.1; positivity)
  unfold highMesh
  simp only [Function.comp_apply]
  rw [he]
  exact add_le_add hP hM

#print axioms majorantInner_grid
#print axioms majorant_row_group
end Response.SATSign
