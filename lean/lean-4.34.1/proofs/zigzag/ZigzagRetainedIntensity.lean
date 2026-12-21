module

public import ZigzagTiltedMarginalExpansion
@[expose] public section

/-! The retained first moment is expressed using the actual fair label
and edge intensities. The excluded labels enter only through fair mass. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def fairIntensity (z : Label n b → ℝ) : ℝ := ∑ s, fairTagged z s

def fairEdgeIntensity (z : Label n b → ℝ) (e : Fin n × Fin n) : ℝ :=
  ∑ s ∈ univ.filter (fun s => e ∈ inside s.val), fairTagged z s

theorem fairEdgeIntensity_sum (R : ER.Edges n) (z : Label n b → ℝ) (w : Fin n × Fin n → ℝ) :
    ∑ e ∈ R, w e * fairEdgeIntensity z e =
      ∑ s, fairTagged z s * (∑ e ∈ inside s.val ∩ R, w e) := by
  unfold fairEdgeIntensity
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have expand : (∑ e ∈ inside s.val ∩ R, fairTagged z s*w e) =
      ∑ e ∈ R, if e ∈ inside s.val then fairTagged z s*w e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  rw [expand]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp [mul_comm]

set_option maxHeartbeats 600000 in
theorem retained_intensity_error (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {η : ℝ} (hη : 0 ≤ η) (small : 3*η*b.choose 2 ≤ 1)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) :
    |(∑ s ∈ univ.filter (retained R), taggedMarginal R θ z s) -
        (fairIntensity z-(∑ e ∈ ER.pairs n, θ e*fairEdgeIntensity z e)/2+
          ∑ e ∈ R, fairEdgeIntensity z e)| ≤
      22*(η*b.choose 2)^2*fairIntensity z+
      η*(b.choose 2+1)*(∑ e ∈ R, fairEdgeIntensity z e)+
      (b.choose 2+2)*(∑ s ∈ univ.filter (fun s => ¬ retained R s), fairTagged z s) := by
  let T := (univ : Finset (Label n b)).filter (retained R)
  let U := (univ : Finset (Label n b)).filter (fun s => ¬ retained R s)
  let m := taggedMarginal R θ z
  let g := fairTagged z
  let A (s : Label n b) := ((inside s.val ∩ R).card:ℝ)
  let Q := b.choose 2
  let v (s : Label n b) := g s*(1+A s-(∑ e ∈ inside s.val, θ e)/2)
  have gn (s : Label n b) : 0 ≤ g s := by unfold g fairTagged; positivity [nn s]
  have Ann (s : Label n b) : 0 ≤ A s := by unfold A; positivity
  have ae : (∑ e ∈ R, fairEdgeIntensity z e) = ∑ s, g s*A s := by
    simpa only [one_mul,sum_const,nsmul_eq_mul,mul_one] using fairEdgeIntensity_sum R z (fun _ => 1)
  have ev : (∑ s, v s) = fairIntensity z-(∑ e ∈ ER.pairs n, θ e*fairEdgeIntensity z e)/2+
      ∑ e ∈ R, fairEdgeIntensity z e := by
    rw [ae,fairEdgeIntensity_sum]
    unfold v fairIntensity
    simp only [inter_eq_left.mpr (inside_subset _),mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
    have h : (∑ s, g s * ((∑ e ∈ inside s.val, θ e)/2)) = (∑ s, g s*(∑ e ∈ inside s.val, θ e))/2 := by
      simp only [← mul_div_assoc,← sum_div]
    rw [h]
    change (∑ s, g s) + _ - _ = (∑ s, g s) - _ + _
    ring
  have main : |(∑ s ∈ T, m s)-(∑ s ∈ T, v s)| ≤
      22*(η*Q)^2*(∑ s, g s)+η*(Q+1)*(∑ s, g s*A s) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g:=fun s => g s*(22*(η*Q)^2 + A s*(η*(Q+1)))) fun s hs =>
        retained_marginal_expansion R θ z s (mem_filter.mp hs).2 (nn s) hη small field).trans ?_)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun s _ _ => by positivity [gn s,Ann s])).trans_eq ?_
    let c := η*(Q+1)
    change (∑ s, g s*(22*(η*Q)^2 + A s*c)) = 22*(η*Q)^2*(∑ s, g s)+c*(∑ s, g s*A s)
    simp only [mul_add,sum_add_distrib,← sum_mul]
    have w : (∑ s, g s*(A s*c)) = (∑ s, g s*A s)*c := by simp only [← mul_assoc,← sum_mul]
    rw [w]
    ring
  have vu : |∑ s ∈ U, v s| ≤ (Q+2)*(∑ s ∈ U, g s) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun s => (Q+2)*g s) fun s _ => ?_).trans_eq ?_)
    · have hA : A s ≤ Q := by
        unfold A Q
        apply Nat.cast_le.mpr
        refine (card_le_card inter_subset_left).trans_eq ?_
        rw [inside_size,(mem_powersetCard.mp s.property).2]
      have hB : |∑ e ∈ inside s.val, θ e| ≤ η*Q :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e he => field e (inside_subset _ he))).trans_eq (by
          rw [sum_const,nsmul_eq_mul,inside_size,(mem_powersetCard.mp s.property).2,mul_comm]))
      unfold v
      rw [abs_mul,abs_of_nonneg (gn s),mul_comm (Q+2:ℝ)]
      refine mul_le_mul_of_nonneg_left ((abs_sub_le _ 0 _).trans ?_) (gn s)
      simp only [sub_zero,zero_sub,abs_neg]
      rw [abs_of_nonneg (by positivity [Ann s] : 0 ≤ 1+A s),abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      exact (by linarith only [hA,hB,small] : 1 + A s + |∑ e ∈ inside s.val, θ e|/2 ≤ Q+2)
    · rw [mul_sum]
  have split : (∑ s, v s) = (∑ s ∈ T, v s)+(∑ s ∈ U, v s) := (sum_filter_add_sum_filter_not _ _ _).symm
  rw [← ev,split,sub_add_eq_sub_sub]
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero,zero_sub,abs_neg]
  exact (add_le_add main vu).trans_eq (by rw [ae,fairIntensity])

end Response.Zigzag.Replica.FibreRepair
