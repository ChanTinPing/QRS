module

public import CriticalQueryTrueResidualActualNativeHoleVariance
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem residual_relative_late_rms_ledger_0795
    (r K A Off B Δ V ε : ℝ) (hr : 1≤r)
    (hKL : r^(397/500:ℝ)≤K) (hKU : K≤r^(199/250:ℝ))
    (hA0 : 0≤A) (hA : A≤r^(201/100:ℝ))
    (hOf : Off≤ε*r^2) (hB0 : 0≤B) (hB : B≤r^(1/200:ℝ))
    (hΔ : Δ≤r^(101/100:ℝ)) (hV : V≤r^(301/100:ℝ)) :
    V+K*A+K^2*Off+2*Δ*(K^2*B)+B*(K^2*B)^2 ≤
      K^2*r^2*(ε+5*r^(-19/50:ℝ)) := by
  have hrp : 0<r := by linarith
  have hK0 : 0≤K := (Real.rpow_nonneg hrp.le _).trans hKL
  have hp (x : ℝ) (j : ℕ) : (r^x)^j=r^(x*(j:ℝ)) := by
    rw [←Real.rpow_mul_natCast hrp.le]
  have qA : r^(401/125:ℝ)≤K^2*r^2*r^(-19/50:ℝ) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hrp.le _) hKL 2
    calc
      _ = (r^(397/500:ℝ))^2*r^2*r^(-19/50:ℝ) := by
        rw [hp,show r^2=r^(2:ℝ) by norm_cast, ←Real.rpow_add hrp,←Real.rpow_add hrp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _))
        (Real.rpow_nonneg hrp.le _)
  have hV' := hV.trans ((Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (301/100:ℝ)≤401/125)).trans qA)
  have hA' : K*A≤K^2*r^2*r^(-19/50:ℝ) := by
    apply (mul_le_mul hKU hA hA0 (Real.rpow_nonneg hrp.le _)).trans
    rw [←Real.rpow_add hrp]
    exact (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (199/250+201/100:ℝ)≤401/125)).trans qA
  have hOf' := mul_le_mul_of_nonneg_left hOf (sq_nonneg K)
  have hD' : Δ*(K^2*B)≤K^2*r^2*r^(-19/50:ℝ) := by
    have hBs := mul_le_mul hΔ hB hB0 (Real.rpow_nonneg hrp.le _)
    rw [←Real.rpow_add hrp] at hBs
    have hpow : r^(101/100+1/200:ℝ)≤r^2*r^(-19/50:ℝ) := by
      rw [show r^2=r^(2:ℝ) by norm_cast,←Real.rpow_add hrp]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    have h := mul_le_mul_of_nonneg_left (hBs.trans hpow) (sq_nonneg K)
    nlinarith only [h]
  have hB' : B*(K^2*B)^2≤K^2*r^2*r^(-19/50:ℝ) := by
    have hB3 := pow_le_pow_left₀ hB0 hB 3
    have hK2 := pow_le_pow_left₀ hK0 hKU 2
    have hKB := mul_le_mul hK2 hB3 (pow_nonneg hB0 _) (pow_nonneg (Real.rpow_nonneg hrp.le _) _)
    rw [hp,hp,←Real.rpow_add hrp] at hKB
    have hpow : r^((199/250:ℝ)*2+(1/200:ℝ)*3)≤r^2*r^(-19/50:ℝ) := by
      rw [show r^2=r^(2:ℝ) by norm_cast,←Real.rpow_add hrp]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    have h := mul_le_mul_of_nonneg_left (hKB.trans hpow) (sq_nonneg K)
    nlinarith only [h]
  linarith only [hV',hA',hOf',hD',hB']

theorem true_residual_relative_rms_0795
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (P : Finset W)
    (D A Off ε r : ℝ) (Δ B : ℕ) (hr : 1≤r) (hN : (Fintype.card W:ℝ)=r^2)
    (hD : r/2≤D) (hE : 0≤ε)
    (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hCodeg : ∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)
    (hOff0 : 0≤Off) (hA0 : 0≤A)
    (hDiag : ∀ x,residualColumnGram (residualMeanCenteredCodegree G) x x≤A)
    (hOff : ∀ x y,x≠y → residualColumnGram (residualMeanCenteredCodegree G) x y≤Off)
    (hU : (Fintype.card W:ℝ)/2≤((residualClosedHole G univ P).card:ℝ))
    (hd : D/2≤forestActualMeanDegree (residualClosedHole G univ P) G)
    (hKL : r^(397/500:ℝ)≤(P.card:ℝ)) (hKU : (P.card:ℝ)≤r^(199/250:ℝ))
    (hA : A≤r^(201/100:ℝ)) (hOf : Off≤ε*r^2)
    (hB : (B:ℝ)≤r^(1/200:ℝ)) (hΔ' : (Δ:ℝ)≤r^(101/100:ℝ))
    (hV : (∑ x,(degreeReal G x-D)^2)≤r^(301/100:ℝ)) :
    residualTrueHoleRelativeVariance G P≤96*((P.card:ℝ)/r)^2*(ε+5*r^(-19/50:ℝ)) := by
  have hr0 : 0<r := by linarith
  have hD0 : 0<D := (half_pos hr0).trans_le hD
  have hn : 0<(Fintype.card W:ℝ) := by rw [hN]; positivity
  have h := true_residual_degree_relative_variance_half_sizes G P D A Off Δ B hΔ hCodeg
    hOff0 hA0 hDiag hOff hn hD0 hU hd
  have hK : ((P.card.choose 2):ℝ)≤(P.card:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow P.card 2
  have hK2 : ((P.card.choose 2*B:ℕ):ℝ)≤(P.card:ℝ)^2*(B:ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  have hBound := residual_relative_late_rms_ledger_0795 r P.card A Off B Δ
    (∑ x,(degreeReal G x-D)^2) ε hr hKL hKU hA0 hA hOf (Nat.cast_nonneg _) hB hΔ' hV
  have hDen : r^4/4≤(Fintype.card W:ℝ)*D^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr0).le hD 2) (sq_nonneg r)
    rw [hN]
    nlinarith only [h]
  apply h.trans
  have hNum : 0≤24*((P.card:ℝ)^2*r^2*(ε+5*r^(-19/50:ℝ))) := by positivity
  calc
    _ ≤ 24*((P.card:ℝ)^2*r^2*(ε+5*r^(-19/50:ℝ)))/((Fintype.card W:ℝ)*D^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hK2 (show 0≤2*(Δ:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK2 2)
        (Nat.cast_nonneg B)
      linarith only [hBound,h1,h2]
    _ ≤ 24*((P.card:ℝ)^2*r^2*(ε+5*r^(-19/50:ℝ)))/(r^4/4) :=
      div_le_div_of_nonneg_left hNum (by positivity) hDen
    _ = _ := by field_simp; ring

#print axioms true_residual_relative_rms_0795
end
end JSP960.CriticalQuery.FixedSample


