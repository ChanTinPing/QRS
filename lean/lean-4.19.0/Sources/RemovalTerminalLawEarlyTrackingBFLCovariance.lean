module

public import RemovalTerminalLawEarlyTrackingBFLPrefix
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

/-- Empirical recentering minimizes the unnormalized squared error. -/
theorem finite_sq_recenter {I : Type*} (S : Finset I) (hS : S.Nonempty)
    (x : I→ℝ) (x₀ : ℝ) :
    let μ := (∑ i ∈ S,x i)/(S.card:ℝ);
    (∑ i ∈ S,(x i-x₀)^2) = (∑ i ∈ S,(x i-μ)^2)+(S.card:ℝ)*(μ-x₀)^2 := by
  let M := (S.card:ℝ)
  let μ := (∑ i ∈ S,x i)/M
  have hM : 0<M := by
    change (0:ℝ)<(S.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hz : (∑ i ∈ S,(x i-μ))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    change (∑ i ∈ S,x i)-M*((∑ i ∈ S,x i)/M)=0
    field_simp [hM.ne']
    simp
  change (∑ i ∈ S,(x i-x₀)^2) = (∑ i ∈ S,(x i-μ)^2)+M*(μ-x₀)^2
  calc
    _ = ∑ i ∈ S, ((x i-μ)^2+2*(μ-x₀)*(x i-μ)+(μ-x₀)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hz,mul_zero,
        add_zero,Finset.sum_const,nsmul_eq_mul]

/-- BFL Lemma 5.2, with constant one by empirical Cauchy–Schwarz
rather than separately bounding both correction terms. -/
theorem finite_uniform_covariance_le {I : Type*} (S : Finset I) (hS : S.Nonempty)
    (x y : I→ℝ) (x₀ y₀ δx δy : ℝ) (hδx : 0≤δx) (hδy : 0≤δy)
    (hx : ∀ i∈S, |x i-x₀|≤δx) (hy : ∀ i∈S, |y i-y₀|≤δy) :
    |(∑ i ∈ S,x i*y i)-(∑ i ∈ S,x i)*(∑ i ∈ S,y i)/(S.card:ℝ)| ≤
      (S.card:ℝ)*δx*δy := by
  let M := (S.card:ℝ)
  let μ := (∑ i ∈ S,x i)/M
  let ν := (∑ i ∈ S,y i)/M
  have hM : 0<M := by
    change (0:ℝ)<(S.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hxsum : (∑ i ∈ S,(x i-μ)^2)≤M*δx^2 := by
    have h := finite_sq_recenter S hS x x₀
    change (∑ i ∈ S,(x i-x₀)^2) = (∑ i ∈ S,(x i-μ)^2)+M*(μ-x₀)^2 at h
    have H : (∑ i ∈ S,(x i-x₀)^2)≤M*δx^2 := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => by
        rw [←sq_abs (x i-x₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i hi) 2
    rw [h] at H
    linarith only [H,show 0≤M*(μ-x₀)^2 by positivity]
  have hysum : (∑ i ∈ S,(y i-ν)^2)≤M*δy^2 := by
    have h := finite_sq_recenter S hS y y₀
    change (∑ i ∈ S,(y i-y₀)^2) = (∑ i ∈ S,(y i-ν)^2)+M*(ν-y₀)^2 at h
    have H : (∑ i ∈ S,(y i-y₀)^2)≤M*δy^2 := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => by
        rw [←sq_abs (y i-y₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i hi) 2
    rw [h] at H
    linarith only [H,show 0≤M*(ν-y₀)^2 by positivity]
  have he : (∑ i ∈ S,(x i-μ)*(y i-ν)) =
      (∑ i ∈ S,x i*y i)-(∑ i ∈ S,x i)*(∑ i ∈ S,y i)/M := by
    calc
      _ = ∑ i ∈ S, (x i*y i-x i*ν-μ*y i+μ*ν) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
          ←Finset.sum_mul,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
        change _ - _*ν- μ*_ + M*(μ*ν) = _
        dsimp [μ,ν]
        field_simp [hM.ne']
        ring
  rw [←he]
  apply (sq_le_sq₀ (abs_nonneg _) (show 0≤M*δx*δy by positivity)).mp
  rw [sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => x i-μ) (fun i => y i-ν)).trans ?_
  have hypos : 0≤∑ i ∈ S,(y i-ν)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have H := mul_le_mul hxsum hysum hypos (show 0≤M*δx^2 by positivity)
  refine H.trans_eq ?_
  ring

end JSP960.RemovalTerminalLaw
