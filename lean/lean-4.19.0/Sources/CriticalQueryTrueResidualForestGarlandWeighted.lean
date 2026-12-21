module

public import CriticalQueryTrueResidualForestGarlandEigen
public import CriticalQueryTrueResidualForestLinkPositive
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestLinkNormalized (p : V→ℝ) (P : V→V→ℝ) : Matrix V V ℝ :=
  fun x y=>Real.sqrt (p x)*(P x y-p y)/Real.sqrt (p y)

omit [Fintype V] [DecidableEq V] in
theorem forest_link_normalized_hermitian (p : V→ℝ) (P : V→V→ℝ)
    (hp : ∀ x,0<p x) (hRev : ∀ x y,p x*P x y=p y*P y x) :
    (forestLinkNormalized p P).IsHermitian := by
  ext x y
  change Real.sqrt (p y)*(P y x-p x)/Real.sqrt (p x) =
    Real.sqrt (p x)*(P x y-p y)/Real.sqrt (p y)
  field_simp [(Real.sqrt_pos.mpr (hp x)).ne',(Real.sqrt_pos.mpr (hp y)).ne']
  have hx := Real.sq_sqrt (hp x).le
  have hy := Real.sq_sqrt (hp y).le
  calc
    _ = p y*(P y x-p x) := by linear_combination (P y x-p x)*hy
    _ = p x*(P x y-p y) := by linear_combination -(hRev x y)
    _ = _ := by linear_combination -(P x y-p y)*hx

omit [DecidableEq V] in
theorem forest_link_normalized_mulVec (p : V→ℝ) (P : V→V→ℝ)
    (hp : ∀ x,0<p x) (g : V→ℝ) (x : V) :
    ((forestLinkNormalized p P) *ᵥ (fun i=>Real.sqrt (p i)*g i)) x =
      Real.sqrt (p x)*(forestLinkApply P g x-forestLinkMean p g) := by
  unfold Matrix.mulVec dotProduct forestLinkNormalized forestLinkApply forestLinkMean
  have hEq (y : V) :
      Real.sqrt (p x)*(P x y-p y)/Real.sqrt (p y)*(Real.sqrt (p y)*g y)=
      Real.sqrt (p x)*((P x y)*g y-p y*g y) := by
    field_simp [(Real.sqrt_pos.mpr (hp y)).ne']
    ring
  simp only [hEq,←mul_sum,sum_sub_distrib]

theorem forest_link_garland_descent (p : V→ℝ) (P : V→V→ℝ)
    (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1)
    (hP : ∀ x y,0≤P x y) (hRow : ∀ x,∑ y,P x y=1)
    (hRev : ∀ x y,p x*P x y=p y*P y x)
    (hConn : ∀ x y,x=y ∨ 0<P x y ∨ ∃ z,0<P x z ∧ 0<P z y)
    (hSq : ∀ g, (∑ x,p x*g x*forestLinkApply P g x)≤∑ x,p x*(forestLinkApply P g x)^2)
    (g : V→ℝ) :
    (∑ x,p x*g x*forestLinkApply P g x)≤(forestLinkMean p g)^2 := by
  let A := forestLinkNormalized p P
  have hStat := forest_link_stationarity_of_reversible p P hRow hRev
  have hHerm := forest_link_normalized_hermitian p P hp hRev
  have hF (f : V→ℝ) :
      let u := fun x=>f x/Real.sqrt (p x)
      f=(fun x=>Real.sqrt (p x)*u x) := by
    funext x
    dsimp only
    field_simp [(Real.sqrt_pos.mpr (hp x)).ne']
  have hMu (u : V→ℝ) : forestLinkMean p (fun x=>forestLinkApply P u x-forestLinkMean p u)=0 := by
    unfold forestLinkMean
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp1,one_mul]
    exact sub_eq_zero.mpr (forest_link_stationary_mean p P hStat u)
  have hDot (u : V→ℝ) :
      ((fun x=>Real.sqrt (p x)*u x) ⬝ᵥ (A *ᵥ (fun x=>Real.sqrt (p x)*u x)))=
        (∑ x,p x*u x*forestLinkApply P u x)-(forestLinkMean p u)^2 := by
    unfold dotProduct
    simp only [A,forest_link_normalized_mulVec p P hp]
    have he (x : V) :
        Real.sqrt (p x)*u x*(Real.sqrt (p x)*(forestLinkApply P u x-forestLinkMean p u))=
          p x*u x*forestLinkApply P u x-p x*u x*forestLinkMean p u := by
      calc
        _ = (Real.sqrt (p x))^2*u x*(forestLinkApply P u x-forestLinkMean p u) := by ring
        _ = _ := by rw [Real.sq_sqrt (hp x).le]; ring
    simp only [he,sum_sub_distrib,←sum_mul]
    unfold forestLinkMean
    ring
  have hDot2 (u : V→ℝ) :
      ((A *ᵥ (fun x=>Real.sqrt (p x)*u x)) ⬝ᵥ (A *ᵥ (fun x=>Real.sqrt (p x)*u x)))=
        (∑ x,p x*(forestLinkApply P u x)^2)-(forestLinkMean p u)^2 := by
    unfold dotProduct
    simp only [A,forest_link_normalized_mulVec p P hp]
    have he (x : V) :
      Real.sqrt (p x)*(forestLinkApply P u x-forestLinkMean p u)*
        (Real.sqrt (p x)*(forestLinkApply P u x-forestLinkMean p u))=
        p x*(forestLinkApply P u x)^2-2*(p x*forestLinkApply P u x)*(forestLinkMean p u)+
          p x*(forestLinkMean p u)^2 := by
      calc
        _ = (Real.sqrt (p x))^2*(forestLinkApply P u x-forestLinkMean p u)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hp x).le]; ring
    simp only [he,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,hp1,one_mul]
    have hS := forest_link_stationary_mean p P hStat u
    unfold forestLinkMean at hS
    rw [hS]
    unfold forestLinkMean
    ring
  have hS (f : V→ℝ) : f ⬝ᵥ (A *ᵥ f)≤(A *ᵥ f) ⬝ᵥ (A *ᵥ f) := by
    nth_rw 1 2 3 4 [hF f]
    rw [hDot,hDot2]
    exact sub_le_sub_right (hSq _) _
  have hUE (f : V→ℝ) (t : ℝ) (hf : f≠0) (ht : 0<t) (he : A *ᵥ f=t • f) : t<1 := by
    let u := fun x=>f x/Real.sqrt (p x)
    have hFu : f=(fun x=>Real.sqrt (p x)*u x) := hF f
    have hu : u≠0 := by
      intro hz
      exact hf (hFu.trans (by rw [hz]; funext x; simp))
    have hEq (x : V) : forestLinkApply P u x-forestLinkMean p u=t*u x := by
      have hh := congrFun he x
      rw [hFu,forest_link_normalized_mulVec p P hp] at hh
      change Real.sqrt (p x)*(forestLinkApply P u x-forestLinkMean p u)=t*(Real.sqrt (p x)*u x) at hh
      have hC := mul_left_cancel₀ (Real.sqrt_pos.mpr (hp x)).ne'
        (hh.trans (by ring : t*(Real.sqrt (p x)*u x)=Real.sqrt (p x)*(t*u x)))
      exact hC
    have hZ := hMu u
    change (∑ x,p x*(forestLinkApply P u x-forestLinkMean p u))=0 at hZ
    simp only [hEq,show ∀ x,p x*(t*u x)=t*(p x*u x) from fun _=>by ring,←mul_sum] at hZ
    have hMean : forestLinkMean p u=0 :=
      (mul_eq_zero.mp (show t*forestLinkMean p u=0 from hZ)).resolve_left ht.ne'
    exact forest_link_positive_eigen_lt_one p P hp hp1 hP hRow hStat hConn u hu hMean t ht
      (fun x=>by simpa only [hMean,sub_zero] using hEq x)
  have h := forest_symmetric_no_positive_form_of_squared A hHerm hS hUE (fun x=>Real.sqrt (p x)*g x)
  rw [hDot] at h
  exact sub_nonpos.mp h
end
end JSP960.CriticalQuery.Predictable
