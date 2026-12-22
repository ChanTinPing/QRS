module

public import TrueFourCyclePhysicalC4Transport
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped BigOperators Classical
noncomputable section

theorem physical_c4_matrix_nonneg (n : ℕ) (g : Graph) (f : CutEdge g→ℝ)
    (hf : ∀ e,0≤f e) (u v : Fin n) : 0≤twoSidePhysicalMatrix n g f u v := by
  unfold twoSidePhysicalMatrix
  split
  · exact hf _
  · exact le_rfl

theorem physical_c4_matrix_pointwise (n : ℕ) (g : Graph) (f : CutEdge g→ℝ)
    {z : ℝ} (hz : ∀ e,f e≤z) (u v : Fin n) :
    twoSidePhysicalMatrix n g f u v≤z*prefixAdjacency g u v := by
  by_cases h : u≠v ∧ canonicalEdge u.val v.val∈g.toFinset
  · simpa only [twoSidePhysicalMatrix,dite_eq_left h,prefixAdjacency,
      ite_eq_left (show u≠v ∧ canonicalEdge u.val v.val∈g from ⟨h.1,List.mem_toFinset.mp h.2⟩),mul_one]
      using hz ⟨canonicalEdge u.val v.val,h.2⟩
  · have h' : ¬(u≠v ∧ canonicalEdge u.val v.val∈g) :=
      fun H=>h ⟨H.1,List.mem_toFinset.mpr H.2⟩
    simp only [twoSidePhysicalMatrix,dite_eq_right h,prefixAdjacency,ite_eq_right h',mul_zero,le_refl]

theorem physical_c4_difference_rows (n : ℕ) (g : Graph) (f k : CutEdge g→ℝ)
    (hf : ∀ e,0≤f e) (hk : ∀ e,0≤k e) (u : Fin n) :
    twoSideRowMass (twoSidePhysicalMatrix n g (fun e=>k e-f e)) u ≤
      (∑ v,twoSidePhysicalMatrix n g k u v)+(∑ v,twoSidePhysicalMatrix n g f u v) := by
  unfold twoSideRowMass
  rw [two_side_physical_matrix_sub,←sum_add_distrib]
  refine sum_le_sum fun v _=>?_
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (physical_c4_matrix_nonneg n g k hk u v),
      abs_of_nonneg (physical_c4_matrix_nonneg n g f hf u v)])

/-- Raw and centred row scales of a bounded occupied field and its
absolute Gram estimate. The signed Gram at the private field is
available separately from its calibrated perturbation. -/
theorem physical_c4_weighted_profile
    (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) {p h q : ℝ}
    (hn : 1≤n) (hp : 0<p) (hp1 : p≤1) (hh : 1≤h) (hScale : h=(n:ℝ)*p^2)
    (hq : 0≤q) (hq' : q≤4/Real.sqrt n)
    (hf : ∀ e,0≤f e ∧ f e≤2/Real.sqrt h)
    (hRow : ∀ u : Fin n,(∑ v,prefixAdjacency g u v)≤3*(n:ℝ)*p)
    (hCode : ∀ u v : Fin n,u≠v → signedSquare (prefixAdjacency g) u v≤2*h) :
    let A : Matrix (Fin n) (Fin n) ℝ := signedCenter (twoSidePhysicalMatrix n g f) q
    (∀ u : Fin n,(∑ v,twoSidePhysicalMatrix n g f u v)≤6*Real.sqrt n) ∧
    (∀ u v,|A u v|≤6/Real.sqrt h) ∧
    (∀ u,twoSideRowMass A u≤10*Real.sqrt n) ∧
    (∀ u,|(A^2) u u|≤60*Real.sqrt n/Real.sqrt h) ∧
    (∀ u v,u≠v→|(A^2) u v|≤72) := by
  intro A
  let N := (n:ℝ)
  let S := Real.sqrt N
  let H := Real.sqrt h
  let a := 2/H
  let b := 4/S
  let X := prefixAdjacency (N:=n) g
  have hN₁ : 1≤N := by unfold N; exact_mod_cast hn
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hS : 0<S := Real.sqrt_pos.mpr hN
  have hH : 0<H := Real.sqrt_pos.mpr (zero_lt_one.trans_le hh)
  have hS₂ : S^2=N := Real.sq_sqrt hN.le
  have hH₂ : H^2=h := Real.sq_sqrt (zero_le_one.trans hh)
  have hSH : S*H=N*p := by
    unfold S H
    rw [hScale,Real.sqrt_mul hN.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hN.le]
  have hHS : H≤S := by
    unfold H S
    apply Real.sqrt_le_sqrt
    rw [hScale]
    exact mul_le_of_le_one_right hN.le (pow_le_one₀ hp.le hp1)
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  have hX (u v : Fin n) : X u v∈Set.Icc (0:ℝ) 1 := by
    unfold X prefixAdjacency
    split <;> norm_num
  have hPt (u v : Fin n) : |A u v|≤a*X u v+b := by
    have hm := physical_c4_matrix_pointwise n g f (fun e=>(hf e).2) u v
    have h0 := physical_c4_matrix_nonneg n g f (fun e=>(hf e).1) u v
    by_cases hUV : u=v
    · subst v
      simpa only [A,signedCenter,ite_true,two_side_physical_matrix_diag,sub_self,sub_zero,abs_zero] using
        add_nonneg (mul_nonneg ha (hX u u).1) hb
    · change |twoSidePhysicalMatrix n g f u v-(q-if u=v then q else 0)|≤_
      rw [ite_eq_right hUV,sub_zero]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h0,abs_of_nonneg hq]
      exact add_le_add hm hq'
  have hAx : a*(3*N*p)=6*S := by
    rw [show 3*N*p=3*(S*H) by rw [hSH]; ring]
    unfold a
    field_simp [hH.ne']; ring
  have hBx : N*b=4*S := by
    unfold b
    rw [←hS₂]
    field_simp [hS.ne']
  have hRows : ∀ u : Fin n,(∑ v,twoSidePhysicalMatrix n g f u v)≤6*S := by
    intro u
    calc
      _ ≤ ∑ v,a*X u v := sum_le_sum fun v _=>physical_c4_matrix_pointwise n g f (fun e=>(hf e).2) u v
      _ = a*(∑ v,X u v) := (mul_sum ..).symm
      _ ≤ 6*S := (mul_le_mul_of_nonneg_left (hRow u) ha).trans_eq hAx
  have hEntry (u v : Fin n) : |A u v|≤6/H := by
    have hB : b≤4/H := div_le_div_of_nonneg_left (by norm_num) hH hHS
    exact (hPt u v).trans ((add_le_add (mul_le_of_le_one_right ha (hX u v).2) hB).trans_eq
      (by unfold a; ring))
  have hAbsRow (u : Fin n) : twoSideRowMass A u≤10*S := by
    unfold twoSideRowMass
    calc
      _ ≤ ∑ v,(a*X u v+b) := sum_le_sum fun v _=>hPt u v
      _ = a*(∑ v,X u v)+N*b := by
        simp [N,sum_add_distrib,mul_sum,nsmul_eq_mul]
      _ ≤ 10*S := (add_le_add ((mul_le_mul_of_nonneg_left (hRow u) ha).trans_eq hAx) hBx.le).trans_eq (by ring)
  refine ⟨hRows,hEntry,hAbsRow,?_,?_⟩
  · intro u
    rw [pow_two,Matrix.mul_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ v,|A u v| * (6/H) := sum_le_sum fun v _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hEntry v u) (abs_nonneg _)
      _ ≤ 60*S/H := by
        rw [←sum_mul]
        exact (mul_le_mul_of_nonneg_right (hAbsRow u) (by positivity)).trans_eq (by ring)
  · intro u v huv
    have hCol : (∑ w,X w v)≤3*N*p := by
      simp_rw [X,prefixAdjacency_symm g _ v]
      exact hRow v
    rw [pow_two,Matrix.mul_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ w,(a*X u w+b)*(a*X w v+b) := sum_le_sum fun w _=>by
        rw [abs_mul]
        exact mul_le_mul (hPt u w) (hPt w v) (abs_nonneg _)
          (add_nonneg (mul_nonneg ha (hX u w).1) hb)
      _ = a^2*signedSquare X u v+(a*b)*((∑ w,X u w)+(∑ w,X w v))+N*b^2 := by
        simp_rw [show ∀ x y : ℝ,(a*x+b)*(a*y+b)=a^2*(x*y)+(a*b)*x+(a*b)*y+b^2 by
          intro x y
          ring, sum_add_distrib,←mul_sum]
        simp [signedSquare,N,nsmul_eq_mul]; ring
      _ ≤ a^2*(2*h)+(a*b)*(6*N*p)+N*b^2 := by
        have hRows' : (∑ w,X u w)+(∑ w,X w v)≤6*N*p := by
          linarith only [hRow u,hCol]
        exact add_le_add_left
          (add_le_add (mul_le_mul_of_nonneg_left (hCode u v huv) (sq_nonneg a))
            (mul_le_mul_of_nonneg_left hRows' (mul_nonneg ha hb))) _
      _ = 72 := by
        rw [←hS₂,←hH₂,show 6*S^2*p=6*(S*H) by rw [hSH,hS₂]; ring]
        unfold a b
        field_simp [hH.ne',hS.ne']; ring

#print axioms physical_c4_difference_rows
#print axioms physical_c4_weighted_profile
end
end JSP960.TrueFourCycle
