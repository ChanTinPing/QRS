module

public import TrueFourCycleHigherOffAcceptedRate
public import TerminalDegreeActualCaps
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open Finset Filter
open scoped BigOperators Topology Classical
noncomputable section

/-- Conditional forecast using a good-terminal window, with no invalid
passage from O_P to conditional expectation. -/
theorem higher_off_forecast_band_of_bad_mass {W : Type*} (D : OutcomeLaw W)
    (good : W→Bool) (x : W→ℝ) (L U B q : ℝ)
    (hL : 0≤L) (hU : 0≤U) (hB : 0≤B)
    (hBound : ∀ w∈D.outcomes, 0≤x w ∧ x w≤B)
    (hWindow : ∀ w∈D.outcomes,good w=true→L≤x w ∧ x w≤U)
    (hBad : prob D (fun w=> !good w)≤q) :
    L*(1-q)≤mean D x ∧ mean D x≤U+q*B := by
  have hMass : ∑ w∈D.outcomes,D.weight w=1 := D.total
  have hlo : ∀ w∈D.outcomes,L*(1-bit (!good w))≤x w := by
    intro w hw
    cases h : good w
    · simpa [h,bit] using (hBound w hw).1
    · simpa [h,bit] using (hWindow w hw h).1
  have hhi : ∀ w∈D.outcomes,x w≤U+B*bit (!good w) := by
    intro w hw
    cases h : good w
    · have hW := (hBound w hw).2
      simp [h,bit]
      linarith only [hW,hU]
    · simpa [h,bit] using (hWindow w hw h).2
  have hLower : L*(1-prob D (fun w=> !good w))≤mean D x := by
    unfold mean prob
    rw [mul_sub,mul_one]
    have hs := Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left
      (hlo w hw) (D.weight_nonneg w hw))
    calc
      _ = ∑ w∈D.outcomes,D.weight w*(L*(1-bit (!good w))) := by
        simp_rw [show ∀ a b : ℝ,a*(L*(1-b))=L*a-L*(a*b) by intros; ring,
          Finset.sum_sub_distrib,←Finset.mul_sum,hMass,mul_one]
      _ ≤ _ := hs
  have hUpper : mean D x≤U+B*prob D (fun w=> !good w) := by
    unfold mean prob
    calc
      _ ≤ ∑ w∈D.outcomes,D.weight w*(U+B*bit (!good w)) := by
        exact Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hhi w hw) (D.weight_nonneg w hw))
      _ = _ := by
        simp_rw [show ∀ a b : ℝ,a*(U+B*b)=U*a+B*(a*b) by intros; ring,
          Finset.sum_add_distrib,←Finset.mul_sum,hMass,mul_one]
  exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left hBad 1) hL).trans hLower,
    hUpper.trans (by nlinarith only [mul_le_mul_of_nonneg_left hBad hB])⟩

theorem higher_off_density_capacity_from_lower_window {n : ℕ} (hn : 6≤n) (p : ℝ)
    (hp : (1/2:ℝ)*(n:ℝ)^(-1/2:ℝ)≤p) :
    (1/256:ℝ)*(n:ℝ)^(3/2:ℝ)≤8*nativeC4DensityCapacity n p := by
  have hx : (6:ℝ)≤n := by exact_mod_cast hn
  have hp₀ : 0≤p := (by positivity : 0≤(1/2:ℝ)*(n:ℝ)^(-1/2:ℝ)).trans hp
  unfold nativeC4DensityCapacity
  have hBound : (n:ℝ)*((n:ℝ)/2)^3*((1/2:ℝ)*(n:ℝ)^(-1/2:ℝ))^5 ≤
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*p^5 := by
    have hMid : ((n:ℝ)/2)^3 ≤ (((n:ℝ)-1)*((n:ℝ)-2))*((n:ℝ)-3) := by
      rw [pow_succ,pow_succ,pow_one]
      have h12 : 0≤((n:ℝ)-1)*((n:ℝ)-2) :=
        mul_nonneg (by linarith only [hx]) (by linarith only [hx])
      gcongr <;> linarith only [hx,h12]
    have hBase : 0≤(1/2:ℝ)*(n:ℝ)^(-1/2:ℝ) := by positivity
    have hN : 0≤(n:ℝ) := by positivity
    have hProd : 0≤(((n:ℝ)-1)*((n:ℝ)-2))*((n:ℝ)-3) := by
      exact mul_nonneg (mul_nonneg (by linarith only [hx]) (by linarith only [hx]))
        (by linarith only [hx])
    have hP5 := pow_le_pow_left₀ hBase hp 5
    calc
      _ ≤ ((n:ℝ)*((((n:ℝ)-1)*((n:ℝ)-2))*((n:ℝ)-3)))*p^5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMid hN) hP5 (pow_nonneg hBase _) (mul_nonneg hN hProd)
      _ = _ := by ring
  have hS : (0:ℝ)<n := by linarith
  have hEq : (n:ℝ)*((n:ℝ)/2)^3*((1/2:ℝ)*(n:ℝ)^(-1/2:ℝ))^5 =
      (1/256:ℝ)*(n:ℝ)^(3/2:ℝ) := by
    rw [mul_pow,←Real.rpow_natCast ((n:ℝ)^(-1/2:ℝ)) 5,←Real.rpow_mul hS.le]
    calc
      _ = (1/256:ℝ)*((n:ℝ)^4*(n:ℝ)^(-1/2*5:ℝ)) := by ring
      _ = _ := by
        rw [←Real.rpow_natCast (n:ℝ) 4,←Real.rpow_add hS]
        norm_num
  nlinarith only [hBound,hEq]

#print axioms higher_off_forecast_band_of_bad_mass
#print axioms higher_off_density_capacity_from_lower_window
end
end JSP960.TrueFourCycle
