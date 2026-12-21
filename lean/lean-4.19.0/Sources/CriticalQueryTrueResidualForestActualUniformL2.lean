module

public import CriticalQueryTrueResidualForestActualHomScalar
public import CriticalQueryTrueResidualForestChordForestSignedRate
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X : Type*}

theorem forest_uniform_l2_of_actual_stationary (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hav : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hMin : ∀ x∈H,D/2≤forestHostDegree H A x)
    (g : X→ℝ) (u : ℝ)
    (hW : forestL2 H (forestHostStationary H A) g≤u) :
    forestL2 H (fun _=>1/(H.card:ℝ)) g≤√2*u := by
  have hw (x : X) (hx : x∈H) :
      1/(H.card:ℝ)≤2*forestHostStationary H A x := by
    unfold forestHostStationary
    rw [hav,←mul_div_assoc]
    apply (le_div_iff₀ (mul_pos hN hD)).2
    have h := hMin x hx
    have he : 1/(H.card:ℝ)*(↑H.card*D)=D := by field_simp
    rw [he]
    linarith
  have hS : forestExpect H (fun _=>1/(H.card:ℝ)) (fun x=>(g x)^2)≤
      2*forestExpect H (forestHostStationary H A) (fun x=>(g x)^2) := by
    unfold forestExpect
    rw [mul_sum]
    exact sum_le_sum (fun x hx=>(mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg _)).trans_eq (by ring))
  unfold forestL2 at hW ⊢
  refine (Real.sqrt_le_sqrt hS).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg _)

theorem forest_actual_chord_marginal_scalar
    (v e E ω : ℝ) (b : ℕ) (hv : 0≤v) (hv1 : v≤1) (he : 0≤e) (hE : 0≤E)
    (hω1 : ω≤1) (hb : 1≤b)
    (hEv : E≤12*(b:ℝ)*√v) (hev : e≤√v) :
    2*e*E+e^2*E^2+4*ω*E^2≤744*(b:ℝ)^2*v := by
  have hb' : (1:ℝ)≤b := by exact_mod_cast hb
  have hE2 := pow_le_pow_left₀ hE hEv 2
  have he2 := pow_le_pow_left₀ he hev 2
  have hsqrt : (√v)^2=v := Real.sq_sqrt hv
  have hx : E^2≤144*(b:ℝ)^2*v := by
    calc
      _≤_ := hE2
      _=144*(b:ℝ)^2*(√v)^2 := by ring
      _=_ := by rw [hsqrt]
  have hy : e^2≤1 := he2.trans (hsqrt.le.trans hv1)
  have heE := mul_le_mul hev hEv hE (Real.sqrt_nonneg _)
  have ha : e*E≤12*(b:ℝ)*v := heE.trans_eq (calc
    _=12*(b:ℝ)*(√v)^2 := by ring
    _=_ := by rw [hsqrt])
  have hab := mul_le_mul_of_nonneg_right hb' (show 0≤12*(b:ℝ)*v by positivity)
  have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg E)
  have h2 := mul_le_mul_of_nonneg_right hω1 (sq_nonneg E)
  nlinarith only [ha,hab,h1,h2,hx]

end
end JSP960.CriticalQuery.Predictable

