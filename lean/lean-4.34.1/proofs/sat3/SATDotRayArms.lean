module

public import SATDotNorthArms
public import SATDotRayPhysical
@[expose] public section

/-! Actual two-arm law. Conditionally on the first arm,
u=(1-a)(1-v), so 62 univariate rows reconstruct the entire base
moment table. The two signs share these same rows. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Arms
open Finset Atom
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)

def left (x : Fin 62) := ((scale-(raw x).1:ℕ):ℝ)/(scale:ℝ)

theorem left_unit (x : Fin 62) : left x ∈ Set.Icc (0:ℝ) 1 := by
  unfold left
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  exact ⟨by positivity, (div_le_one hs).mpr (by exact_mod_cast Nat.sub_le scale (raw x).1)⟩

theorem den_sub (x : Idx) : den x - vn x = scale * (raw x.2).1 := by
  obtain ⟨_,hb,_⟩ := admissible x.2
  unfold den vn
  rw [Nat.sub_mul,mul_comm (raw x.2).1 (raw x.1).1,mul_add]
  have h := Nat.mul_le_mul_left (raw x.1).1 hb
  rw [mul_comm (raw x.1).1 scale] at h
  omega

theorem conditional_u (x : Idx) : u x = left x.1 * (1 - v x) := by
  have hd : (0:ℝ) < den x := by exact_mod_cast den_pos x
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have hq : (den x:ℝ) - vn x = (scale:ℝ) * (raw x.2).1 := by
    rw [← Nat.cast_sub (vn_lt x).le,den_sub,Nat.cast_mul]
  unfold u v left un
  rw [Nat.cast_mul,(one_sub_div hd.ne' : (1:ℝ)-(vn x:ℝ)/den x =
     ((den x:ℝ)-vn x)/den x),hq]
  field_simp

def row (x : Fin 62) (i j : ℕ) :=
  ∑ y : Fin 62,w (x,y) * u (x,y)^i * v (x,y)^j

theorem row_step (x : Fin 62) (i j : ℕ) :
    row x (i+1) j = left x * (row x i j - row x i (j+1)) := by
  unfold row
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [pow_succ,pow_succ,conditional_u]
  ring

theorem row_zero (x : Fin 62) (j : ℕ) :
    row x 0 j = ∑ y : Fin 62,w (x,y) * v (x,y)^j := by
  simp [row]

theorem row_sum (i j : ℕ) : (∑ x, row x i j) =
    moment w u v (fun a => (1-u a)*(1-v a)) i j 0 := by
  simp only [moment,Fintype.sum_prod_type,pow_zero,mul_one,row]

theorem minus_zero (j : ℕ) : minus w v j 0 = (∑ x,row x 0 j) := by
  simp only [minus,Fintype.sum_prod_type,pow_zero,mul_one,row]

theorem w_flip (x : Idx) : w x.swap = w x := by
  simp only [w,wt,Prod.fst_swap,Prod.snd_swap,mul_comm (raw x.2).2 (raw x.1).2]

theorem u_flip (x : Idx) : u x.swap = v x := by
  simp only [u,v,den,un,vn,Prod.fst_swap,Prod.snd_swap,
    add_comm (raw x.2).1 (raw x.1).1,mul_comm (raw x.2).1 (raw x.1).1]

theorem v_flip (x : Idx) : v x.swap = u x := (u_flip x.swap).symm

def core := kernelRead (moments w u v)

section
attribute [local irreducible] score

theorem from_triangle {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hl : 0.315 ≤ mixed ν 2 0)
    (hu : mixed ν 2 0 ≤ 0.393)
    {A : RayIndex → RayIndex → ℤ} (hs : ∀ i j, A i j = A j i)
    (hcheck : ∀ q ∈ rayBands, RayWindowNegative A q)
    (cut : RayIndex → ℝ)
    (ho : ∀ i j, j < i → scaleEta * core (rayS i) (rayT i) (rayS j) (rayT j) ≤
         decodeZ rayY (A i j)*weight (rayS i))
    (hd : ∀ i, scaleEta * (core (rayS i) (rayT i) (rayS i) (rayT i)
         + (cut i+0.00030)) ≤ decodeZ rayY (A i i)*weight (rayS i))
    {c : ℝ} (he : c ≤ rayErr) :
    score (envelope w u v cut) (fun _ => 0) rayWeight rayOld rayR c (rayX ν) < 0 := by
  have hEnv : ∀ i j, envelope w u v cut i j ≤ decodeZ rayY (A i j) :=
    envelope_upper w u v (Equiv.prodComm (Fin 62) (Fin 62))
      w_flip u_flip v_flip cut (A := A) hs ho hd
  exact @ray_middle_negative ν hc hκ hl hu A hcheck (envelope w u v cut) hEnv c he

end

#print axioms conditional_u
#print axioms row_step
#print axioms from_triangle

end Response.SATSign.Middle.NorthFinite.Arms
