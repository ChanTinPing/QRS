module

public import TerminalDegreeLateEnergyPortableRisk
public import TerminalDegreeLateEnergyPortableRate
public import CriticalQueryTrueResidualForestT4ErrorRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Finset Filter Topology
open JSP960.BookSingleSurvival IntegerCut OffPathEnvelope
open JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem late_degree_portable_error_bound {η a : ℝ} (hη : 0<η) (hη1 : η≤1/2)
    (ha : 0<a) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop, 0≤lateDegreePortableError η a q 2 3 n ∧
      lateDegreePortableError η a q 2 3 n ≤
        (32+64*t4CutErrorConstant 3)*((n:ℝ)^(-q+2*η)+(n:ℝ)^(57*η-1/2))/(n:ℝ) := by
  have hS := (t4_arbitrary_cut_spread_limit ha hη hη1 q hq 2).2
  filter_upwards [hS.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2)),eventually_ge_atTop (12:ℕ)]
    with n hs hn
  let x : ℝ := n
  let p := actualFraction η n
  let D := actualCodegreeTarget η n
  let S := lateDegreePortableSpread η a q 2 n
  let C := t4CutErrorConstant 3
  let B := (3:ℝ)^2 + (16*((3:ℝ)+4))/((3:ℝ)/4)^2*(scale D)^27
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤n by omega)
  have hx : 0<x := by linarith
  have hco := integer_cut_polynomial_corridor hη.le hη1 hn
  have hp : 0≤p := (Real.rpow_pos_of_pos hx _).le.trans hco.1
  have hD : 0≤D := (Real.rpow_pos_of_pos hx _).le.trans hco.2.2.1
  have hS₀ : 0≤S := Real.exp_nonneg _
  have hS₂ : S≤2 := le_of_lt hs
  have hC : 0≤C := by unfold C t4CutErrorConstant; positivity
  have hscale₀ : 0≤scale D := (scale_pos hD).le
  have hB₀ : 0≤B := by dsimp [B]; positivity
  have hB : B≤C*x^(54*η) := by
    have h1 : 1≤x^(2*η) := Real.one_le_rpow hx1 (by positivity)
    have h1' : 1≤x^(54*η) := Real.one_le_rpow hx1 (by positivity)
    have hDhi : D≤4*x^(2*η) := by
      have hh := hco.2.2.2
      change D≤4*(x^η)^2 at hh
      rw [←Real.rpow_natCast (x^η),←Real.rpow_mul hx.le,show η*((2:ℕ):ℝ)=2*η by push_cast; ring] at hh
      exact hh
    have hSc : scale D≤9*x^(2*η) := by unfold scale; linarith only [hDhi,h1]
    have hSc' := pow_le_pow_left₀ hscale₀ hSc (27:ℕ)
    have hEq : (9*x^(2*η))^(27:ℕ)=9^(27:ℕ)*x^(54*η) := by
      rw [mul_pow,←Real.rpow_natCast (x^(2*η)),←Real.rpow_mul hx.le]
      congr 2
      push_cast
      ring
    rw [hEq] at hSc'
    have hM := mul_le_mul_of_nonneg_left hSc'
      (by positivity : 0≤(16*((3:ℝ)+4))/((3:ℝ)/4)^2)
    have hAdd := mul_le_mul_of_nonneg_left h1' (sq_nonneg (3:ℝ))
    dsimp [B,C,t4CutErrorConstant]
    nlinarith only [hM,hAdd]
  have hpHi : p≤2*x^(η-1/2) := by rw [Real.rpow_sub hx,←mul_div_assoc]; exact hco.2.1
  have hErr : lateDegreePortableError η a q 2 3 n = 4*(x^(-q)*S*p^2+S*p^3*B) := by
    norm_num [lateDegreePortableError,x,S,p,D,B]
  rw [hErr]
  change 0≤4*(x^(-q)*S*p^2+S*p^3*B) ∧
    4*(x^(-q)*S*p^2+S*p^3*B)≤(32+64*C)*(x^(-q+2*η)+x^(57*η-1/2))/x
  refine ⟨by positivity,?_⟩
  have hP2 := pow_le_pow_left₀ hp hpHi 2
  have hP3 := pow_le_pow_left₀ hp hpHi 3
  have hp2 : (2*x^(η-1/2))^2=4*x^(2*η-1) := by
    rw [mul_pow,←Real.rpow_natCast (x^(η-1/2)),←Real.rpow_mul hx.le]
    congr 2 <;> push_cast <;> ring
  have hp3 : (2*x^(η-1/2))^3=8*x^(3*η-3/2) := by
    rw [mul_pow,←Real.rpow_natCast (x^(η-1/2)),←Real.rpow_mul hx.le]
    congr 2 <;> push_cast <;> ring
  rw [hp2] at hP2
  rw [hp3] at hP3
  have hL : x^(-q)*S*p^2≤x^(-q)*2*(4*x^(2*η-1)) := by gcongr
  have hR : S*p^3*B≤2*(8*x^(3*η-3/2))*(C*x^(54*η)) := by gcongr
  have hDiv (r : ℝ) : x^r/x=x^(r-1) := calc
    _ = x^r/x^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hx _ _).symm
  have hL' : x^(-q)*2*(4*x^(2*η-1))=8*x^(-q+2*η)/x := by
    rw [mul_div_assoc,hDiv,show (-q+2*η-1)=-q+(2*η-1) by ring,Real.rpow_add hx]
    ring
  have hR' : 2*(8*x^(3*η-3/2))*(C*x^(54*η))=16*C*x^(57*η-1/2)/x := by
    rw [mul_div_assoc,hDiv,
      show (57*η-1/2-1)=(3*η-3/2)+54*η by ring,Real.rpow_add hx]
    ring
  rw [hL'] at hL
  rw [hR'] at hR
  have h₁ : 0≤(64*C)*x^(-q+2*η)/x := by positivity
  have h₂ : 0≤32*x^(57*η-1/2)/x := by positivity
  calc
    _ ≤ 4*(8*x^(-q+2*η)/x+16*C*x^(57*η-1/2)/x) := by linarith only [hL,hR]
    _ ≤ _ := by
      have he : (32+64*C)*(x^(-q+2*η)+x^(57*η-1/2))/x -
          4*(8*x^(-q+2*η)/x+16*C*x^(57*η-1/2)/x) =
          (64*C)*x^(-q+2*η)/x+32*x^(57*η-1/2)/x := by ring
      linarith only [he,h₁,h₂]

#print axioms late_degree_portable_error_bound
end
end JSP960.BookPrivateCavity.SameM
