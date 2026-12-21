module

public import SATDotRayRace
public import SATDotRayPin
@[expose] public section
open Finset
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SATSign.Schur (binMass binMass_nonneg binMass_succ)
open Response.SAT.Reflection.Ray (shift_coeff)
open Response.SATModel.Field.Mesh.Ray (point point_pos coin)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def W0 (p q : ℝ) := p+q-p*q
theorem fixed_pair (x : Arms.Idx) :
    Bound (point x.2).val (point x.1).val (W0 (point x.2).val (point x.1).val)
      (Arms.u x) (Arms.v x) (1-Arms.u x-Arms.v x) := by
  let p := (point x.2).val
  let q := (point x.1).val
  have hp : 0 < p := point_pos _
  have hq : 0 < q := point_pos _
  have hp' : p ≤ 1 := (point x.2).property.2
  have hq' : q ≤ 1 := (point x.1).property.2
  have hs : (0:ℝ) < Arms.scale := by exact_mod_cast Arms.scale_pos
  have hw : 0 < W0 p q := by unfold W0;nlinarith only [hp,hq,hq']
  have hD : (Arms.den x:ℝ) = (Arms.scale:ℝ)^2 * W0 p q := by
    have ht : (Arms.raw x.1).1*(Arms.raw x.2).1 ≤ Arms.scale*((Arms.raw x.1).1+(Arms.raw x.2).1) :=
      (Nat.mul_le_mul_right _ (Arms.admissible x.1).2.1).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    simp only [Arms.den,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_add,W0,p,q,point]
    field_simp
    ring
  have hu : W0 p q * Arms.u x = p*(1-q) := by
    simp only [Arms.u,Arms.un,Nat.cast_mul,Nat.cast_sub (Arms.admissible x.1).2.1,hD]
    field_simp
    simp only [p,q,point]
    field_simp
  have hv : W0 p q * Arms.v x = (1-p)*q := by
    simp only [Arms.v,Arms.vn,Nat.cast_mul,Nat.cast_sub (Arms.admissible x.2).2.1,hD]
    field_simp
    simp only [p,q,point]
    field_simp
  refine ⟨hp.le,hp',hq.le,hq',hw,by unfold W0;ring,hu,hv,?_⟩
  change W0 p q * _ = p*q
  rw [mul_sub,mul_sub,mul_one,hu,hv]
  unfold W0
  ring

theorem pair_coin (x : Arms.Idx) : coin x.2 * coin x.1 = Arms.w x := by
  rw [coin,coin,Arms.w,Arms.wt,Nat.cast_mul,mul_comm ((Arms.raw x.1).2:ℝ),div_mul_div_comm,sq]

variable {p q W u v c : ℝ}

theorem square_cap (h : Bound p q W u v c) (n s r : ℕ) :
    ∑ i ∈ range n, Response.Observation.coeff i * binMass p (i+2) (s+2) *
      binMass q (i+2) (r+2) ≤ Response.Observation.coeff s * I u v c (s+2) (r+2) * W := by
  let e := Response.Observation.coeff s
  have he : 0 ≤ e := by unfold e Response.Observation.coeff; positivity
  have eq (i : ℕ) :
      Response.Observation.coeff i * binMass p (i+2) (s+2) * binMass q (i+2) (r+2) =
      e * p^2 * ((1-q)^2 * (binMass p i s * binMass q i (r+2)) +
      2*(1-q)*q * (binMass p i s * binMass q i (r+1)) +
      q^2 * (binMass p i s * binMass q i r)) := by
    rw [shift_coeff,SATSign.Schur.waitMass,binMass_succ q (i+1) (r+2),
      binMass_succ q i (r+2),show r+2-1=r+1 by omega,binMass_succ q i (r+1)]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,e]
    ring
  simp_rw [eq]
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  apply (mul_le_mul_iff_right₀ h.hw).mp
  have hd := sub_nonneg.mpr h.hq'
  have hq := h.hq
  have H := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (col_cap h n s (r+2)) (sq_nonneg (1-q)))
      (mul_le_mul_of_nonneg_left (col_cap h n s (r+1)) (show 0 ≤ 2*(1-q)*q by positivity)))
      (mul_le_mul_of_nonneg_left (col_cap h n s r) (sq_nonneg q))) (show 0 ≤ e*p^2 by positivity)
  refine le_trans (le_of_eq ?_) (H.trans_eq ?_)
  · unfold col
    ring
  · rw [bridge]
    change _ = W*(e*_ * W)
    linear_combination -e*(W*u+p*(1-q))*D u v c s (r+2)*h.hu -
      2*e*W*c*D u v c s (r+1)*h.hu - 2*e*p*(1-q)*D u v c s (r+1)*h.hc -
      e*(W*c+p*q)*D u v c s r*h.hc

#print axioms square_cap
end Response.SATSign.Middle.NorthFinite.Atom.Race
