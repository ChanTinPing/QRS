module

public import CriticalQueryTrueResidualForestSpectralNoPointwiseProbability
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X Ω : Type*}

/-- The centered sixth-trace functional controls both the true mean defect
and the excess above the realized mean. No pointwise degree premise. -/
def forestTraceControl (H : Finset X) (G : SimpleGraph X) (d a : ℝ) : Prop :=
    d/2≤forestActualMeanDegree H G ∧
    (forestActualMeanDegree H G-d)^2≤a*d^2/5 ∧
    forestClosedSixMass H (forestAdjMatrix G)-(forestActualMeanDegree H G)^6≤a*d^6

theorem forest_trace_control_fail_mass (O : Finset Ω) (w : Ω→ℝ) (G : Ω→SimpleGraph X)
    (H : Finset X) (d u a : ℝ) (hd : 0<d) (ha : 0<a) (ha1 : a≤1/16)
    (hN : 0<(H.card:ℝ)) (hw : ∀ i ∈ O,0≤w i) (hw1 : ∑ i ∈ O,w i=1)
    (hMu : d*(1-u)≤forestExpect O w (fun i=>forestActualMeanDegree H (G i)))
    (hTrace : forestExpect O w (fun i=>forestClosedSixMass H (forestAdjMatrix (G i)))≤d^6*(1+u)) :
    (by
      classical
      exact (∑ i ∈ O,if ¬forestTraceControl H (G i) d a then w i else 0)≤7*u/a) := by
  classical
  let m := fun i=>forestActualMeanDegree H (G i)
  let t := fun i=>forestClosedSixMass H (forestAdjMatrix (G i))
  let Z := fun i=>t i-d^6-6*d^5*(m i-d)
  have hEx (i : Ω) : 0≤t i-(m i)^6 := by
    exact sub_nonneg.mpr (forest_sixth_at_least_degree_mean H _ hN
      (fun x _ y _=>forest_adj_matrix_symm (G i) x y) (m i) (forest_actual_mean_degree_eq H (G i) hN))
  have hZ (i : Ω) : t i-(m i)^6+5*d^4*(m i-d)^2≤Z i := by
    have hm := forest_actual_mean_degree_nonneg H (G i)
    change 0≤m i at hm
    have h := mul_nonneg (sq_nonneg (m i-d))
      (show 0≤(m i)^4+2*d*(m i)^3+3*d^2*(m i)^2+4*d^3*m i by positivity)
    unfold Z
    nlinarith only [h]
  have hEZ : forestExpect O w Z≤7*u*d^6 := by
    have hC : (∑ i ∈ O,w i*(6*d^5*(m i-d))) =
        6*d^5*((∑ i ∈ O,w i*m i)-(∑ i ∈ O,w i)*d) := by
      rw [sum_mul,←sum_sub_distrib,mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    have he : forestExpect O w Z=forestExpect O w t-d^6-6*d^5*(forestExpect O w m-d) := by
      unfold forestExpect Z
      simp only [mul_sub,sum_sub_distrib,←sum_mul,hw1,one_mul]
      congr 3
      rw [mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    rw [he]
    have hM := mul_le_mul_of_nonneg_left hMu (show 0≤6*d^5 by positivity)
    nlinarith only [hM,hTrace]
  have hDom (i : Ω) : ¬forestTraceControl H (G i) d a → a*d^6≤Z i := by
    intro hi
    by_cases hg : a*d^6≤Z i
    · exact hg
    exfalso
    have hg' := lt_of_not_ge hg
    have hMD : d/2≤m i := by
      by_cases hM : d/2≤m i
      · exact hM
      exfalso
      have hM' := lt_of_not_ge hM
      have hm := forest_actual_mean_degree_nonneg H (G i)
      have hA : (d/2)^2≤(d-m i)^2 :=
        pow_le_pow_left₀ (half_pos hd).le (by linarith only [hM']) _
      have hA' := mul_le_mul_of_nonneg_left hA (show 0≤5*d^4 by positivity)
      have hB := mul_le_mul_of_nonneg_right ha1 (pow_nonneg hd.le 6)
      nlinarith only [hg',hA',hEx i,hZ i,hB,pow_nonneg hd.le 6]
    have hSmall : t i-(m i)^6≤a*d^6 := by
      have hNon : 0≤5*d^4*(m i-d)^2 := by positivity
      linarith only [hZ i,hg',hNon]
    have hV : (m i-d)^2≤a*d^2/5 := by
      apply (mul_le_mul_iff_right₀ (show 0<5*d^4 by positivity)).mp
      have he : 5*d^4*(a*d^2/5)=a*d^6 := by ring
      rw [he]
      linarith only [hZ i,hg',hEx i]
    exact hi ⟨hMD,hV,hSmall⟩
  have hPos : 0<a*d^6 := mul_pos ha (pow_pos hd 6)
  apply (mul_le_mul_iff_left₀ hPos).mp
  calc
    _ = ∑ i ∈ O,(if ¬forestTraceControl H (G i) d a then w i else 0)*(a*d^6) :=
      sum_mul _ _ _
    _ ≤ forestExpect O w Z := by
      apply sum_le_sum
      intro i hi
      by_cases h : ¬forestTraceControl H (G i) d a
      · rw [ite_eq_left h]
        exact mul_le_mul_of_nonneg_left (hDom i h) (hw i hi)
      · rw [ite_eq_right h,zero_mul]
        exact mul_nonneg (hw i hi) (by linarith only [hZ i,hEx i,show 0≤5*d^4*(m i-d)^2 by positivity])
    _ ≤ _ := hEZ.trans_eq (by field_simp [ha.ne'])
end
end JSP960.CriticalQuery.FixedSample
