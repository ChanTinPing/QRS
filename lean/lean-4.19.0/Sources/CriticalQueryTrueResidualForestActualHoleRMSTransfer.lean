module

public import CriticalQueryTrueResidualForestActualSparsePower
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*}

theorem degree_sum_centered_minimal (H : Finset X)
    (f : X→ℝ) (m c : ℝ) (hm : ∑ x∈H,f x=(H.card:ℝ)*m) :
    (∑ x∈H,(f x-m)^2)≤∑ x∈H,(f x-c)^2 := by
  have he : (∑ x∈H,(f x-c)^2)= (∑ x∈H,(f x-m)^2)+(H.card:ℝ)*(m-c)^2 := by
    calc
      _=∑ x∈H,((f x-m)^2+2*(m-c)*(f x-m)+(m-c)^2) :=
        sum_congr rfl (fun x _=>by ring)
      _=_ := by
        simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hm]
        ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- RMS transfer through a true omitted hole. The pointwise row approximation
is centered at each original anchor's actual degree, not at a global constant;
the input RMS and sup degrees stay separate. -/
theorem forest_hole_degree_rms_transfer [DecidableEq X] (H R : Finset X) (hHR : H⊆R)
    (old new : X→ℝ) (D M c e U : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hm : ∑ x∈H,new x=(H.card:ℝ)*D)
    (hU : ∑ x∈R,(old x-M)^2≤U)
    (hRows : ∀ x∈H,|new x-c*old x|≤e) :
    (∑ x∈H,1/(H.card:ℝ)*(new x/D-1)^2) ≤
      (2*c^2*U+2*(H.card:ℝ)*e^2)/((H.card:ℝ)*D^2) := by
  have hV : (∑ x∈H,(new x-c*M)^2)≤2*c^2*U+2*(H.card:ℝ)*e^2 := by
    have hLoc (x : X) (hx : x∈H) :
        (new x-c*M)^2≤2*c^2*(old x-M)^2+2*e^2 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) (hRows x hx) 2
      rw [sq_abs] at he
      nlinarith only [he,sq_nonneg (new x-c*old x-c*(old x-M))]
    refine (sum_le_sum hLoc).trans ?_
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    have hSub : (∑ x∈H,(old x-M)^2)≤∑ x∈R,(old x-M)^2 :=
      sum_le_sum_of_subset_of_nonneg hHR (fun x _ _=>sq_nonneg _)
    have hCoef : 0≤2*c^2 := by positivity
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (hSub.trans hU) hCoef) _).trans_eq (by ring)
  have hs := degree_sum_centered_minimal H new D (c*M) hm
  have hEq : (∑ x∈H,1/(H.card:ℝ)*(new x/D-1)^2)=
      (∑ x∈H,(new x-D)^2)/((H.card:ℝ)*D^2) := by
    rw [sum_div]
    exact sum_congr rfl (fun _ _=>by field_simp [hD.ne',hN.ne'])
  rw [hEq]
  exact div_le_div_of_nonneg_right (hs.trans hV) (by positivity)

theorem forest_hole_degree_sup_transfer [DecidableEq X] (H : Finset X)
    (old new : X→ℝ) (D M c e σ : ℝ) (hN : 0<(H.card:ℝ))
    (hm : ∑ x∈H,new x=(H.card:ℝ)*D)
    (hRows : ∀ x∈H,|new x-c*old x|≤e) (hSup : ∀ x∈H,|old x-M|≤σ) :
    ∀ x∈H,|new x-D|≤2*(e+|c| * σ) := by
  have hQ (x : X) (hx : x∈H) : |new x-c*M|≤e+|c| * σ := by
    rw [show new x-c*M=(new x-c*old x)+c*(old x-M) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hRows x hx)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hSup x hx) (abs_nonneg _)))
  have hm' : |D-c*M|≤e+|c| * σ := by
    have he : (∑ x∈H,(new x-c*M))=(H.card:ℝ)*(D-c*M) := by
      simp [sum_sub_distrib,sum_const,nsmul_eq_mul,hm]
      ring
    have h := abs_sum_le_sum_abs (fun x=>new x-c*M) H
    rw [he,abs_mul,abs_of_pos hN] at h
    have hh : (∑ x∈H,|new x-c*M|)≤(H.card:ℝ)*(e+|c| * σ) := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hQ
    exact (mul_le_mul_iff_right₀ hN).mp (h.trans hh)
  intro x hx
  rw [show new x-D=(new x-c*M)-(D-c*M) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hQ x hx) hm').trans_eq (by ring))

end
end JSP960.CriticalQuery.Predictable

