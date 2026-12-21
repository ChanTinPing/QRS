module

public import TerminalDegreePrivateForkMass
@[expose] public section

/-! Numeric envelope for the physical first-extra arm counts. The short
roster pays one extra edge after dividing by the initial neighbor
count; the long roster pays a whole fixed late length. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
noncomputable section

theorem degree_first_extra_factorial_budget
    (A B C : Finset ℕ) (N s₀ : ℕ) {p D σ d K : ℝ}
    (hn : 0<(N:ℝ)) (hp : 0<p) (hD : 1≤D) (hScale : D=(N:ℝ)*p^2)
    (hDen : (N:ℝ)*p/2≤d) (hK : 0≤K)
    (F : ℕ→ℕ→ℕ→ℝ)
    (hS : ∀ a∈A,∀ b∈B,∀ c∈C,a+b+c<s₀ →
      F a b c≤K*(N:ℝ)^σ*D^(a+b+c+1)/d*
        ((scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c))
    (hL : ∀ a∈A,∀ b∈B,∀ c∈C,s₀≤a+b+c →
      F a b c≤K*(N:ℝ)^σ*(4*D)^(a+b+c-s₀)*
        ((scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c)) :
    (∑ a∈A,∑ b∈B,∑ c∈C,F a b c)≤
      K*(N:ℝ)^σ*(2*p+(D^s₀)⁻¹)*(scale D)^15 := by
  have hD0 : 0<D := by linarith
  have hDen0 : 0<d := lt_of_lt_of_le (by positivity) hDen
  have hTB := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD0
  let Z := K*(N:ℝ)^σ
  let W := 4*D
  let x := 2*timeBudget D
  have hZ : 0≤Z := by positivity
  have hW : 0<W := by positivity
  have hx : 0≤x := by positivity
  have hDinv : 0≤(D^s₀)⁻¹ := by positivity
  have hRat : D/d≤2*p := by
    apply (div_le_iff₀ hDen0).mpr
    have hh := mul_le_mul_of_nonneg_left hDen (show 0≤2*p by positivity)
    rw [hScale]
    nlinarith
  have hCoef (j : ℕ) : W^j*coeff x j=coeff (4*(2*D)*timeBudget D) j := by
    unfold coeff
    rw [←mul_div_assoc,←mul_pow]
    congr 1
    dsimp only [W,x]
    ring
  have hCommon (a b c : ℕ) : 0≤(scale D)^3*coeff x a*coeff x b*coeff x c := by
    have ha := coeff_nonneg hx a
    have hb := coeff_nonneg hx b
    have hc := coeff_nonneg hx c
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (scale_pos hD0.le).le _) ha) hb) hc
  apply degree_three_path_factorial_sum A B C hD0 (by positivity : 0≤2*D) (le_refl _)
    (show 0≤Z*(2*p+(D^s₀)⁻¹) by positivity) F
  intro a ha b hb c hc
  let s := a+b+c
  let H := (scale D)^3*coeff x a*coeff x b*coeff x c
  have hHH : 0≤H := hCommon a b c
  have hWDS : D^s≤W^s := pow_le_pow_left₀ hD0.le (by dsimp [W]; linarith) _
  have hRewrite : Z*(2*p+(D^s₀)⁻¹)*W^s*H =
      Z*(2*p+(D^s₀)⁻¹)*(scale D)^3*
        coeff (4*(2*D)*timeBudget D) a *
        coeff (4*(2*D)*timeBudget D) b * coeff (4*(2*D)*timeBudget D) c := by
    rw [←hCoef,←hCoef,←hCoef]
    dsimp only [s,H]
    simp only [pow_add]
    ring
  rw [←hRewrite]
  by_cases hss : s<s₀
  · calc
      _≤Z*D^(s+1)/d*H := hS a ha b hb c hc hss
      _=Z*D^s*(D/d)*H := by rw [pow_succ]; ring
      _≤Z*W^s*(2*p)*H := by
        apply mul_le_mul_of_nonneg_right _ hHH
        exact mul_le_mul (mul_le_mul_of_nonneg_left hWDS hZ) hRat (by positivity) (by positivity)
      _=Z*(2*p)*W^s*H := by ring
      _≤_ := by gcongr; exact le_add_of_nonneg_right hDinv
  · have hSat : s₀≤s := Nat.le_of_not_gt hss
    have hWide : W^(s-s₀)≤W^s*(D^s₀)⁻¹ := by
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0<D^s₀)).mpr
      calc
        _≤W^(s-s₀)*W^s₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0.le (by dsimp [W]; linarith) _) (by positivity)
        _=W^s := by rw [←pow_add,Nat.sub_add_cancel hSat]
    calc
      _≤Z*W^(s-s₀)*H := hL a ha b hb c hc hSat
      _≤Z*(W^s*(D^s₀)⁻¹)*H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWide hZ) hHH
      _=Z*(D^s₀)⁻¹*W^s*H := by ring
      _≤_ := by gcongr; exact le_add_of_nonneg_left (show 0≤2*p by positivity)

#print axioms degree_first_extra_factorial_budget
end
end JSP960.TerminalDegreeAdaptive
