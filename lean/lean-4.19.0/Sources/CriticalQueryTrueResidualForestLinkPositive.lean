module

public import CriticalQueryTrueResidualForestLiftPairCentered
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

def forestLinkApply (P : V→V→ℝ) (g : V→ℝ) (x : V) : ℝ :=
  ∑ y,P x y*g y

def forestLinkMean (p : V→ℝ) (g : V→ℝ) : ℝ := ∑ x,p x*g x

theorem forest_link_stationary_mean (p : V→ℝ) (P : V→V→ℝ)
    (hS : ∀ y, ∑ x,p x*P x y=p y) (g : V→ℝ) :
    forestLinkMean p (forestLinkApply P g)=forestLinkMean p g := by
  unfold forestLinkMean forestLinkApply
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,hS]

theorem forest_link_stationarity_of_reversible (p : V→ℝ) (P : V→V→ℝ)
    (hP : ∀ x,∑ y,P x y=1) (hRev : ∀ x y,p x*P x y=p y*P y x) :
    ∀ y, ∑ x,p x*P x y=p y := by
  intro y
  calc
    _ = ∑ x,p y*P y x := sum_congr rfl (fun _ _=>hRev _ _)
    _ = _ := by rw [←mul_sum,hP,mul_one]

theorem forest_link_positive_eigen_lt_one (p : V→ℝ) (P : V→V→ℝ)
    (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1)
    (hP : ∀ x y,0≤P x y) (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,p x*P x y=p y)
    (hConn : ∀ x y,x=y ∨ 0<P x y ∨ ∃ z,0<P x z ∧ 0<P z y)
    (g : V→ℝ) (hg : g≠0) (hMean : forestLinkMean p g=0)
    (t : ℝ) (_ht : 0<t) (hT : ∀ x,forestLinkApply P g x=t*g x) :
    t<1 := by
  classical
  let J := ∑ x,∑ y,p x*P x y*(g x-g y)^2
  have hNorm : 0<∑ x,p x*(g x)^2 := by
    obtain ⟨x,hx⟩:=Function.ne_iff.mp hg
    have hPos : 0<p x*(g x)^2 := mul_pos (hp x) (sq_pos_of_ne_zero hx)
    exact hPos.trans_le (single_le_sum (fun i _=>mul_nonneg (hp i).le (sq_nonneg _)) (mem_univ x))
  have hId : J=2*(1-t)*(∑ x,p x*(g x)^2) := by
    have hSq (x y : V) : p x*P x y*(g x-g y)^2=
        (g x)^2*(p x*P x y)+(g y)^2*(p x*P x y)-2*(p x*g x*(P x y*g y)) := by ring
    have hS₁ : (∑ x,∑ y,(g x)^2*(p x*P x y))=∑ x,p x*(g x)^2 := by
      apply sum_congr rfl
      intro x _
      rw [←mul_sum,←mul_sum,hRow,mul_one,mul_comm]
    have hS₂ : (∑ x,∑ y,(g y)^2*(p x*P x y))=∑ x,p x*(g x)^2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [←mul_sum,hStat,mul_comm]
    have hC : (∑ x,∑ y,2*(p x*g x*(P x y*g y)))=2*t*(∑ x,p x*(g x)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [←mul_sum]
      change 2*(p x*g x*forestLinkApply P g x)=2*t*(p x*(g x)^2)
      rw [hT]
      ring
    unfold J
    simp only [hSq,sum_add_distrib,sum_sub_distrib,hS₁,hS₂,hC]
    ring
  have hN (x y : V) : 0≤p x*P x y*(g x-g y)^2 :=
    mul_nonneg (mul_nonneg (hp x).le (hP x y)) (sq_nonneg _)
  have hJ : 0≤J := sum_nonneg (fun x _=>sum_nonneg (fun y _=>hN x y))
  have hLe : t≤1 := by
    by_contra! h
    rw [hId] at hJ
    linarith only [mul_neg_of_neg_of_pos (show 2*(1-t)<0 by linarith) hNorm,hJ]
  by_contra! ht'
  have hEq : t=1 := le_antisymm hLe ht'
  have hj0 : J=0 := by rw [hId,hEq,sub_self,mul_zero,zero_mul]
  have hEdge (a b : V) (hE : 0<P a b) : g a=g b := by
    have h1 := single_le_sum (f:=fun y=>p a*P a y*(g a-g y)^2) (fun y _=>hN a y) (mem_univ b)
    have h2 := single_le_sum (f:=fun x=>∑ y,p x*P x y*(g x-g y)^2)
      (fun x _=>sum_nonneg (fun y _=>hN x y)) (mem_univ a)
    have hu : p a*P a b*(g a-g b)^2≤0 := by
      exact (h1.trans h2).trans_eq hj0
    by_contra h
    exact (not_lt_of_ge hu) (mul_pos (mul_pos (hp a) hE) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  have hConst (a b : V) : g a=g b := by
    rcases hConn a b with h|h|⟨z,h1,h2⟩
    · exact congrArg g h
    · exact hEdge a b h
    · exact (hEdge a z h1).trans (hEdge z b h2)
  apply hg
  funext x
  have hS : forestLinkMean p g=g x := by
    unfold forestLinkMean
    calc
      _ = ∑ y,p y*g x := sum_congr rfl (fun y _=>by rw [hConst y x])
      _ = _ := by rw [←sum_mul,hp1,one_mul]
  exact hS.symm.trans hMean

end
end JSP960.CriticalQuery.Predictable
