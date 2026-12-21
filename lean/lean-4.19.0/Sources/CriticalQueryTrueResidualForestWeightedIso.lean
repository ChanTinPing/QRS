module

public import CriticalQueryTrueResidualForestUniformGarland
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem forest_link_negative_of_centered (p : V→ℝ) (P : V→V→ℝ)
    (hp : ∑ x,p x=1) (hRow : ∀ x,∑ y,P x y=1)
    (hSt : ∀ y,∑ x,p x*P x y=p y)
    (hC : ∀ f : V→ℝ,forestLinkMean p f=0→
      (∑ x,∑ y,p x*P x y*f x*f y)≤0) (g : V→ℝ) :
    (∑ x,p x*g x*forestLinkApply P g x)≤(forestLinkMean p g)^2 := by
  let c := forestLinkMean p g
  let f := fun x=>g x-c
  have hF : forestLinkMean p f=0 := by
    unfold forestLinkMean f
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp,one_mul]
    exact sub_self _
  have h0 := hC f hF
  have he (x y : V) : p x*P x y*f x*f y =
      (p x*g x)*(P x y*g y) - c*(p x*g x*P x y) - c*(p x*P x y*g y) + c^2*(p x*P x y) := by
    unfold f
    ring
  have h1 : (∑ x,∑ y,(p x*g x)*(P x y*g y))=∑ x,p x*g x*forestLinkApply P g x := by
    unfold forestLinkApply
    simp only [←mul_sum]
  have h2 : (∑ x,∑ y,p x*g x*P x y)=c := by
    simp only [←mul_sum,hRow,mul_one,c,forestLinkMean]
  have h3 : (∑ x,∑ y,p x*P x y*g y)=c := by
    rw [sum_comm]
    simp only [←sum_mul,hSt,c,forestLinkMean]
  have h4 : (∑ x,∑ y,p x*P x y)=1 := by
    simp only [←mul_sum,hRow,mul_one,hp]
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,h1,h2,h3,h4,hRow,mul_one,hp] at h0
  change (∑ x,p x*g x*forestLinkApply P g x)-c*c-c*c+c^2≤0 at h0
  change _≤c^2
  nlinarith only [h0]

omit [DecidableEq V] in
theorem forest_link_negative_of_weighted_isom (p : V→ℝ) (P : V→V→ℝ)
    (hp : ∑ x,p x=1) (hRow : ∀ x,∑ y,P x y=1)
    (hSt : ∀ y,∑ x,p x*P x y=p y)
    {X : Type*} [Fintype X] (e : X≃V) (W : X→X→ℝ) (a : ℝ) (ha : 0<a)
    (hExact : ∀ x y,p (e x)*P (e x) (e y)=a*W x y)
    (hNeg : ∀ f : X→ℝ,(∑ x,∑ y,W x y*f x)=0→
      (∑ x,∑ y,W x y*f x*f y)≤0) (g : V→ℝ) :
    (∑ x,p x*g x*forestLinkApply P g x)≤(forestLinkMean p g)^2 := by
  apply forest_link_negative_of_centered p P hp hRow hSt _ g
  intro f hf
  have hh : (∑ x,∑ y,p x*P x y*f x)=0 := by
    simp only [←sum_mul,←mul_sum,hRow,mul_one]
    exact hf
  have hm : (∑ x : X,∑ y : X,W x y*f (e x))=0 := by
    have h := Fintype.sum_equiv e (fun x=>∑ y,p (e x)*P (e x) y*f (e x))
      (fun x=>∑ y,p x*P x y*f x) (fun _=>rfl)
    rw [hh] at h
    have hR (x : X) :
        (∑ y,p (e x)*P (e x) y*f (e x))=a*∑ y,W x y*f (e x) := by
      rw [←Fintype.sum_equiv e (fun y=>p (e x)*P (e x) (e y)*f (e x)) _ (fun _=>rfl)]
      simp only [hExact,mul_assoc,mul_sum]
    simp only [hR,←mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  have h := mul_nonpos_of_nonneg_of_nonpos ha.le (hNeg (f∘e) hm)
  have he : (∑ x,∑ y,p x*P x y*f x*f y)=a*∑ x : X,∑ y : X,W x y*f (e x)*f (e y) := by
    rw [←Fintype.sum_equiv e (fun x=>∑ y,p (e x)*P (e x) y*f (e x)*f y) _ (fun _=>rfl),mul_sum]
    apply sum_congr rfl
    intro x _
    rw [←Fintype.sum_equiv e (fun y=>p (e x)*P (e x) (e y)*f (e x)*f (e y)) _ (fun _=>rfl),mul_sum]
    apply sum_congr rfl
    intro y _
    rw [hExact]
    ring
  rwa [he]
end
end JSP960.CriticalQuery.Predictable
