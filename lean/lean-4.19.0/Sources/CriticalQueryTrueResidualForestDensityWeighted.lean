module

public import CriticalQueryTrueResidualForestActualHoleDensity
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*}

/-- The deterministic signed expectation mechanism. Once the true chance
of retaining two vertices is replaced by a product of smoothly
degree-dependent weights, the constant term cancels and the remaining
error is proportional to the *empirical degree variance*. -/
theorem forest_centered_weighted_density_l2 (H : Finset V)
    (A : V→V→ℝ) (p d D c ℓ : ℝ) (hp : 0≤p) (hc : 0≤c)
    (hA : ∀ x∈H,∀ y∈H,0≤A x y) (hSym : ∀ x y,A x y=A y x)
    (hd : d=p*(H.card:ℝ))
    (hD : ∀ x∈H,∑ y∈H,A x y≤D)
    (hMass : ∑ x∈H,∑ y∈H,A x y=(H.card:ℝ)*d)
    (f : V→ℝ)
    (hLip : ∀ x∈H,|f x-c|≤ℓ*|(∑ y∈H,A x y)-d|) :
    |∑ x∈H,∑ y∈H,(A x y-p)*f x*f y|≤
      (2*c*ℓ+(D+d)*ℓ^2)*(∑ x∈H,((∑ y∈H,A x y)-d)^2) := by
  let g := fun x=>f x-c
  let e := fun x=>(∑ y∈H,A x y)-d
  let B := fun x y=>A x y-p
  let S := ∑ x∈H,(e x)^2
  have hRow (x : V) : ∑ y∈H,B x y=e x := by simp [B,e,hd,sum_sub_distrib,nsmul_eq_mul,mul_comm p]
  have hZero : ∑ x∈H,∑ y∈H,B x y=0 := by
    simp only [B,sum_sub_distrib,sum_const,nsmul_eq_mul,hMass]
    rw [hd]
    ring
  have hSymB (x y : V) : B x y=B y x := by simp [B,hSym x y]
  have hCol (y : V) : ∑ x∈H,B x y=e y :=
    (sum_congr rfl (fun x _=>hSymB x y)).trans (hRow y)
  have hLin : |∑ x∈H,g x*e x|≤ℓ*S := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro x hx
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hLip x hx) (abs_nonneg _)).trans_eq (by
      rw [mul_assoc,←sq, sq_abs])
  have hQuad : |∑ x∈H,∑ y∈H,B x y*g x*g y|≤(D+d)*ℓ^2*S := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hAtom (x y : V) (hx : x∈H) (hy : y∈H) :
        |B x y*g x*g y|≤(A x y+p)*(g x^2+g y^2)/2 := by
      rw [abs_mul,abs_mul]
      have hB : |B x y|≤A x y+p := by
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hA x hx y hy),abs_of_nonneg hp])
      have hg : |g x| * |g y|≤(g x^2+g y^2)/2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        simpa only [sq_abs,mul_comm,mul_left_comm,mul_assoc] using
          two_mul_le_add_sq (|g x|) (|g y|)
      rw [mul_assoc]
      exact (mul_le_mul hB hg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (add_nonneg (hA x hx y hy) hp)).trans_eq (by ring)
    calc
      _ ≤ ∑ x∈H,∑ y∈H,(A x y+p)*(g x^2+g y^2)/2 := by
        apply sum_le_sum
        intro x hx
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun y hy=>hAtom x y hx hy))
      _ = ∑ x∈H,(∑ y∈H,(A x y+p))*g x^2 := by
        have he : (∑ x∈H,∑ y∈H,(A x y+p)*g y^2)=(∑ x∈H,∑ y∈H,(A x y+p)*g x^2) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro x _
          exact sum_congr rfl (fun y _=>by rw [hSym y x])
        have hSplit (x y : V) : (A x y+p)*(g x^2+g y^2)/2=
            ((A x y+p)*g x^2)/2+((A x y+p)*g y^2)/2 := by ring
        simp_rw [hSplit,sum_add_distrib,←sum_div,he]
        have hh : (∑ x∈H,∑ y∈H,(A x y+p)*g x^2)=
            ∑ x∈H,(∑ y∈H,(A x y+p))*g x^2 := by
          apply sum_congr rfl
          intro x _
          rw [sum_mul]
        rw [hh,←add_div,←two_mul]
        simp only [←sum_add_distrib]
        exact mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)
      _ ≤ (D+d)*ℓ^2*S := by
        rw [mul_sum]
        apply sum_le_sum
        intro x hx
        have hRow' : (∑ y∈H,(A x y+p))≤D+d := by
          rw [sum_add_distrib,sum_const,nsmul_eq_mul,hd,mul_comm p]
          exact add_le_add_right (hD x hx) _
        have hPos : 0≤D+d := (sum_nonneg (fun y hy=>add_nonneg (hA x hx y hy) hp)).trans hRow'
        have hSq : g x^2≤ℓ^2*(e x)^2 := by
          simpa only [mul_pow,sq_abs] using
            (pow_le_pow_left₀ (abs_nonneg _) (hLip x hx) 2)
        exact (mul_le_mul hRow' hSq (sq_nonneg _) hPos).trans_eq (by ring)
  have hExp :
      (∑ x∈H,∑ y∈H,B x y*f x*f y)=2*c*(∑ x∈H,g x*e x)+(∑ x∈H,∑ y∈H,B x y*g x*g y) := by
    have hF (x y : V) : B x y*f x*f y=B x y*c^2+
        c*(B x y*g x)+c*(B x y*g y)+B x y*g x*g y := by unfold g; ring
    simp_rw [hF,sum_add_distrib,←sum_mul,←mul_sum,hRow]
    -- collect the second linear term after transposing its two sums
    have he : (∑ x∈H,∑ y∈H,B x y*g y)=∑ y∈H,e y*g y := by
      rw [sum_comm]
      simp_rw [←sum_mul,hCol]
    have he' : (∑ x∈H,∑ y∈H,B x y*g x)=∑ x∈H,e x*g x := by
      simp_rw [←sum_mul,hRow]
    rw [he,he']
    have hc0 : (∑ x∈H,e x)=0 := by simpa only [hRow] using hZero
    rw [hc0]
    simp_rw [mul_comm (e _) (g _)]
    ring
  change |∑ x∈H,∑ y∈H,B x y*f x*f y|≤_
  rw [hExp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hc)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hLin (mul_nonneg (by norm_num) hc)) hQuad).trans_eq (by ring)

end
end JSP960.CriticalQuery.FixedSample

