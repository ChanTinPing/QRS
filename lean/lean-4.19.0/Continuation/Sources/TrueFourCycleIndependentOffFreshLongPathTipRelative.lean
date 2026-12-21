module

public import TrueFourCycleIndependentOffFreshNativeLongFamily
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Turn relative endpoint path count and per-path tip count into the
native relative count. The tip is allowed to depend on the entire
chosen path; no independence, common eligible list, or fake extra
link edge enters the estimate. -/
theorem off_fresh_long_path_tip_relative {ι : Type*}
    (paths : Finset ι) (tips : ι→ℕ) (m : ℕ) (h d D δ : ℝ)
    (hh : 0<h) (hd : 0<d) (hD : 0<D) (hδ : 0≤δ) (hδ' : δ≤1/2)
    (hDegree : |D-d|≤δ*d)
    (hPaths : |(paths.card:ℝ)-h^m/D|≤δ*(h^m/D))
    (hTips : ∀ p∈paths, |(tips p:ℝ)-h|≤δ*h) :
    |(∑ p∈paths,(tips p:ℝ))-(h/d)*h^m|≤7*δ*((h/d)*h^m) := by
  let M := h^m*h
  let A := ∑ p∈paths,(tips p:ℝ)
  let q := (paths.card:ℝ)
  have hM : 0≤M := by dsimp [M]; positivity
  have hδ1 : 0≤1-δ := by linarith
  have hδ2 : 0≤1+δ := by linarith
  have hDlo : (1-δ)*d≤D := by nlinarith only [(abs_le.mp hDegree).1]
  have hDhi : D≤(1+δ)*d := by nlinarith only [(abs_le.mp hDegree).2]
  have hPlo : (1-δ)*(h^m/D)≤q := by dsimp [q]; nlinarith only [(abs_le.mp hPaths).1]
  have hPhi : q≤(1+δ)*(h^m/D) := by dsimp [q]; nlinarith only [(abs_le.mp hPaths).2]
  have hTlo : q*((1-δ)*h)≤A := by
    have H := Finset.sum_le_sum (s:=paths) (f:=fun _ => (1-δ)*h)
      (g:=fun p => (tips p:ℝ)) (fun p hp=>by
        change (1-δ)*h≤(tips p:ℝ)
        nlinarith only [(abs_le.mp (hTips p hp)).1])
    simpa [A,q,Finset.sum_const,nsmul_eq_mul] using H
  have hThi : A≤q*((1+δ)*h) := by
    have H := Finset.sum_le_sum (s:=paths) (f:=fun p => (tips p:ℝ))
      (g:=fun _ => (1+δ)*h) (fun p hp=>by
        change (tips p:ℝ)≤(1+δ)*h
        nlinarith only [(abs_le.mp (hTips p hp)).2])
    simpa [A,q,Finset.sum_const,nsmul_eq_mul] using H
  have hAL : (1-δ)^2*M/D≤A := by
    refine le_trans ?_ hTlo
    convert mul_le_mul_of_nonneg_right hPlo (mul_nonneg hδ1 hh.le) using 1
    dsimp [M]
    ring
  have hAU : A≤(1+δ)^2*M/D := by
    refine hThi.trans ?_
    convert mul_le_mul_of_nonneg_right hPhi (mul_nonneg hδ2 hh.le) using 1
    dsimp [M]
    ring
  have hPolyH : (1+δ)^2 ≤ (1+7*δ)*(1-δ) := by
    nlinarith only [mul_nonneg hδ (show 0≤1/2-δ by linarith)]
  have hPolyL : (1-7*δ)*(1+δ) ≤ (1-δ)^2 := by
    nlinarith only [hδ,sq_nonneg δ]
  have hUpper : A≤(1+7*δ)*(M/d) := by
    refine hAU.trans ((div_le_iff₀ hD).mpr ?_)
    calc
      _ ≤ ((1+7*δ)*(1-δ))*M := mul_le_mul_of_nonneg_right hPolyH hM
      _ = ((1+7*δ)*(M/d))*((1-δ)*d) := by field_simp [hd.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDlo (by positivity)
  have hLower : (1-7*δ)*(M/d)≤A := by
    by_cases hsg : 0≤1-7*δ
    · refine ((le_div_iff₀ hD).mpr ?_).trans hAL
      calc
        _ ≤ ((1-7*δ)*(M/d))*((1+δ)*d) := mul_le_mul_of_nonneg_left hDhi
          (mul_nonneg hsg (div_nonneg hM hd.le))
        _ = ((1-7*δ)*(1+δ))*M := by field_simp [hd.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPolyL hM
    · apply le_trans _ (le_trans (by positivity : (0:ℝ)≤(1-δ)^2*M/D) hAL)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsg) (div_nonneg hM hd.le)
  have hTarget : (h/d)*h^m=M/d := by dsimp [M]; ring
  rw [hTarget]
  change |A-M/d|≤7*δ*(M/d)
  exact abs_le.mpr ⟨by linarith only [hLower],by linarith only [hUpper]⟩

#print axioms off_fresh_long_path_tip_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
