module

public import CriticalQueryTrueResidualForestActualOriginalRowPhysical
public import CriticalQueryTrueResidualForestActualOriginalOmissionRMS
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_original_anchor_row_exponent (R k B : ℝ) (hR : 1≤R)
    (hkU : k≤2*R) (hB : 0≤B) (hB' : (B+1)^2≤4*R^(1/100:ℝ)) :
    let tr := R^(53/100:ℝ)
    let θ := tr/(4*R*(B+1)^2)
    0≤θ ∧ θ*(B+1)≤1 ∧ k*(θ*(B+1))^2-θ*tr≤-R^(1/20:ℝ)/32 := by
  dsimp only
  let tr := R^(53/100:ℝ)
  let θ := tr/(4*R*(B+1)^2)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hB1 : 1≤B+1 := by linarith only [hB]
  have hBp : 0<B+1 := zero_lt_one.trans_le hB1
  have ht0 : 0<tr := by unfold tr; positivity
  have htr : tr≤R := by
    unfold tr
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
      (show (53/100:ℝ)≤1 by norm_num)
  have hθ : 0≤θ := by unfold θ; positivity
  have he : θ*(B+1)=tr/(4*R*(B+1)) := by unfold θ; field_simp [hR0.ne',hBp.ne']
  refine ⟨hθ,?_,?_⟩
  · change θ*(B+1)≤1
    rw [he]
    apply (div_le_iff₀ (by positivity : 0<4*R*(B+1))).mpr
    rw [one_mul]
    have h := mul_le_mul_of_nonneg_left hB1 (show 0≤4*R by positivity)
    nlinarith only [h,htr,hR0]
  · have h1 := mul_le_mul_of_nonneg_right hkU (sq_nonneg (θ*(B+1)))
    have hh : 2*R*(θ*(B+1))^2-θ*tr=-tr^2/(8*R*(B+1)^2) := by
      rw [he]
      unfold θ
      field_simp
      ring
    change k*(θ*(B+1))^2-θ*tr≤_
    refine ((sub_le_sub_right h1 (θ*tr)).trans_eq hh).trans ?_
    have hD : 8*R*(B+1)^2≤32*R^(101/100:ℝ) := by
      exact (mul_le_mul_of_nonneg_left hB' (by positivity : 0≤8*R)).trans_eq (by
        calc
          _ = 32*(R^(1:ℝ)*R^(1/100:ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [←Real.rpow_add hR0]; congr 2; norm_num)
    have hN := div_le_div_of_nonneg_left (sq_nonneg tr) (by positivity : 0<8*R*(B+1)^2) hD
    have hEq : tr^2/(32*R^(101/100:ℝ))=R^(1/20:ℝ)/32 := by
      unfold tr
      rw [←Real.rpow_mul_natCast hR0.le]
      have hPow : R^(53/100*(2:ℕ):ℝ)/R^(101/100:ℝ)=R^(1/20:ℝ) := by
        rw [←Real.rpow_sub hR0]; congr 1; norm_num
      rw [show R^(53/100*(2:ℕ):ℝ)/(32*R^(101/100:ℝ))=
        (R^(53/100*(2:ℕ):ℝ)/R^(101/100:ℝ))/32 by
          rw [div_div,mul_comm (32:ℝ)],hPow]
    rw [hEq] at hN
    simpa only [neg_div] using neg_le_neg hN

#print axioms forest_original_anchor_row_exponent
end
end JSP960.CriticalQuery.FixedSample
