module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Exact scalar specializations of the ordinary and mixed third
physical derivative budgets (B=G=2). No stochastic or analytic flow
hypotheses are used to envelope their numerical right-hand sides. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

def nativeThirdJetQ (P : ℝ) : ℝ := 100000*P^6

def nativeThirdJetC (P : ℝ) : ℝ := 200000*P^3*nativeThirdJetQ P

def nativeThirdJetF (P : ℝ) : ℝ := 2000000*P^5*nativeThirdJetQ P

def nativeThirdJetF2 (P : ℝ) : ℝ := 2000000*P^4*nativeThirdJetF P

def nativeThirdOrdinaryF (P h : ℝ) : ℝ :=
  let P₁ := P/h
  let Q₁ := P/h
  let P₂ := nativeThirdJetQ P/h^2
  let Q₂ := nativeThirdJetQ P/h^2
  2*(2*(36*Q₁*Q₂+48*Q₁^3+3*(2*P₁+6*Q₁)*(2*P₂+6*Q₂+12*Q₁^2)+(2*P₁+6*Q₁)^3)+
      (9*((2*P₂+6*Q₂+12*Q₁^2)+(2*P₁+6*Q₁)^2))/h)

def nativeThirdOrdinaryZ (P h : ℝ) : ℝ :=
  let P₁ := P/h
  let Q₁ := P/h
  let P₂ := nativeThirdJetQ P/h^2
  let Q₂ := nativeThirdJetQ P/h^2
  (2/h)*((24*Q₁*Q₂+32*Q₁^3+3*(2*P₁+4*Q₁)*(2*P₂+4*Q₂+8*Q₁^2)+(2*P₁+4*Q₁)^3)+
      (3*((2*P₂+4*Q₂+8*Q₁^2)+(2*P₁+4*Q₁)^2)))

def nativeThirdMixedF (P h a : ℝ) : ℝ :=
  let m₁ := P/h
  let n₁ := P/h
  let m₂ := nativeThirdJetQ P/h^2
  let n₂ := nativeThirdJetQ P/h^2
  let m₃ := nativeThirdJetF P/h^3
  let M₁ := P*h
  let N₁ := P
  let M₂ := nativeThirdJetC P
  let N₂ := nativeThirdJetC P/h
  let K := 4*h
  2*(2*m₃*a*2*K+2*(3*(12*n₁*N₂+16*n₁^2*N₁)+(3*(2*m₁+6*n₁)*(2*M₂+6*N₂+12*n₁*N₁)+
      (2*m₁+6*n₁)^2*(2*M₁+6*N₁)+3*((2*m₂+6*n₂+12*n₁^2)+(2*m₁+6*n₁)^2)*K)))

def nativeThirdMixedZ (P h : ℝ) : ℝ :=
  let m₁ := P/h
  let n₁ := P/h
  let m₂ := nativeThirdJetQ P/h^2
  let n₂ := nativeThirdJetQ P/h^2
  let M₁ := P*h
  let N₁ := P
  let M₂ := nativeThirdJetC P
  let N₂ := nativeThirdJetC P/h
  let K := 4*h
  (2/h)*(24*n₁*N₂+32*n₁^2*N₁+3*(2*m₁+4*n₁)*(2*M₂+4*N₂+8*n₁*N₁)+
      (2*m₁+4*n₁)^2*(2*M₁+4*N₁)+3*((2*m₂+4*n₂+8*n₁^2)+(2*m₁+4*n₁)^2)*K)


theorem native_third_ordinary_sources (P h : ℝ) :
    let Q := nativeThirdJetQ P
    nativeThirdOrdinaryF P h=(912*P*Q+3392*P^3+144*Q+1368*P^2)/h^3 ∧
    nativeThirdOrdinaryZ P h=(264*P*Q+784*P^3)/h^4+(36*Q+264*P^2)/h^3 := by
  intro Q
  constructor
  · dsimp only [nativeThirdOrdinaryF,Q]
    simp only [div_eq_mul_inv,←inv_pow]
    ring
  · dsimp only [nativeThirdOrdinaryZ,Q]
    simp only [div_eq_mul_inv,←inv_pow]
    ring

theorem native_third_mixed_sources (P h a : ℝ) (hh : h≠0) :
    let Q := nativeThirdJetQ P
    let C := nativeThirdJetC P
    let F := nativeThirdJetF P
    nativeThirdMixedF P h a=(32*a*F+720*P*C+2880*P^3)/h^2+
      (192*P*C+512*P^3+384*Q+3648*P^2)/h ∧
    nativeThirdMixedZ P h=(192*P*C+640*P^3)/h^3+
      (72*P*C+144*P^3+144*Q+1056*P^2)/h^2 := by
  intro Q C F
  have hi : h*h⁻¹=1 := mul_inv_cancel₀ hh
  constructor
  · dsimp only [nativeThirdMixedF]
    simp only [div_eq_mul_inv,←inv_pow]
    calc
      _ = (32*a*F+720*P*C+2880*P^3)*(h⁻¹)^2+
            (192*P*C+512*P^3+384*Q+3648*P^2)*h⁻¹+
            (32*a*F*(h⁻¹)^2+(512*P^3+384*Q+3648*P^2)*h⁻¹)*(h*h⁻¹-1) := by
              dsimp only [Q,C,F]; ring
      _ = _ := by rw [hi,sub_self,mul_zero,add_zero]
  · dsimp only [nativeThirdMixedZ]
    simp only [div_eq_mul_inv,←inv_pow]
    calc
      _ = (192*P*C+640*P^3)*(h⁻¹)^3+(72*P*C+144*P^3+144*Q+1056*P^2)*(h⁻¹)^2+
             (144*P^3+144*Q+1056*P^2)*(h⁻¹)^2*(h*h⁻¹-1) := by
               dsimp only [Q,C]; ring
      _ = _ := by rw [hi,sub_self,mul_zero,add_zero]

#print axioms native_third_ordinary_sources
#print axioms native_third_mixed_sources
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

