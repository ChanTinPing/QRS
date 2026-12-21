module

public import CriticalQueryTrueResidualForestDownUpProject
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def forestLiftBottomMass (p : FiniteLaw X) (D : X→FiniteLaw Y) (y : Y) : ℝ :=
  ∑ x,p.mass x*(D x).mass y

theorem forest_lift_bottom_nonneg (p : FiniteLaw X) (D : X→FiniteLaw Y) (y : Y) :
    0≤forestLiftBottomMass p D y :=
  sum_nonneg (fun x _=>mul_nonneg (p.nonneg x) ((D x).nonneg y))

def forestLiftBottom (p : FiniteLaw X) (D : X→FiniteLaw Y) : FiniteLaw Y where
  mass := forestLiftBottomMass p D
  nonneg := forest_lift_bottom_nonneg p D
  total := by
    unfold forestLiftBottomMass
    rw [sum_comm]
    simp only [←mul_sum,(fun x=>(D x).total),mul_one,p.total]

def forestLiftUp (p : FiniteLaw X) (D : X→FiniteLaw Y) (y : Y) : FiniteLaw X :=
  if hy : 0<forestLiftBottomMass p D y then
    { mass := fun x=>p.mass x*(D x).mass y/forestLiftBottomMass p D y
      nonneg := fun x=>div_nonneg (mul_nonneg (p.nonneg x) ((D x).nonneg y)) hy.le
      total := by rw [←sum_div]; exact div_self hy.ne' }
  else p

theorem forest_lift_up_bayes (p : FiniteLaw X) (D : X→FiniteLaw Y) (x : X) (y : Y) :
    p.mass x*(D x).mass y=(forestLiftBottom p D).mass y*(forestLiftUp p D y).mass x := by
  change _=forestLiftBottomMass p D y*_
  unfold forestLiftUp
  split
  · rename_i hy
    field_simp [hy.ne']
  · rename_i hy
    have he : forestLiftBottomMass p D y=0 :=
      le_antisymm (le_of_not_gt hy) (forest_lift_bottom_nonneg p D y)
    rw [he,zero_mul]
    have h := single_le_sum (f:=fun a=>p.mass a*(D a).mass y)
      (fun i _=>mul_nonneg (p.nonneg i) ((D i).nonneg y)) (mem_univ x)
    change p.mass x*(D x).mass y≤forestLiftBottomMass p D y at h
    exact le_antisymm (h.trans_eq he) (mul_nonneg (p.nonneg x) ((D x).nonneg y))

theorem forest_lift_up_triple_symm (p : FiniteLaw X) (D : X→FiniteLaw Y) (x : X) (y : Y) (x' : X) :
    downUpTripleWeight p D (forestLiftUp p D) x y x'=
      downUpTripleWeight p D (forestLiftUp p D) x' y x :=
  down_up_triple_weight_symmetric_of_bayes p (forestLiftBottom p D) D (forestLiftUp p D)
    (forest_lift_up_bayes p D) x x' y
end
end JSP960.CriticalQuery.Predictable
