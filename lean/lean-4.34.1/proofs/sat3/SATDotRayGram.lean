module

public import SATDotRayReal
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection.Ray
open ER (Law)
open Disk
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {ρ σ τ : Law} {M N A B : ChannelLaw}

def G (M N A B : ChannelLaw) (t : ℝ) :=
  P M N A B + t*(R M N A B + R M N B A)/2

theorem four (a b c d : Stamp) (x y t : ℝ) :
    0 ≤ x^2*(positive a a + 2*t*positive a b + t^2*positive b b) +
      y^2*(positive c c + 2*t*positive c d + t^2*positive d d) +
      2*x*y*(positive a c + t*positive a d + t*positive c b + t^2*positive b d) := by
  let f := fun i : Bool × Bool => if i.1 then (if i.2 then a else b) else (if i.2 then c else d)
  have h := stamp_pos f (fun i => (if i.1 then x else y) * (if i.2 then 1 else t))
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,f,ite_true,Bool.false_eq_true,ite_false] at h
  rw [sym b a,sym c a,sym d a,sym b c,sym d b,sym d c] at h
  linarith only [h]

theorem gram (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (ht : safe τ) (hb : Calibrated τ B)
    (x y t : ℝ) (ht' : t^2 = 1) :
    0 ≤ x^2*G M N A A t + y^2*G M N B B t + 2*x*y*G M N A B t := by
  have h := four (xstamp hr hm hn hs ha) (ystamp hr hm hn hs ha)
    (xstamp hr hm hn ht hb) (ystamp hr hm hn ht hb) x y t
  simp only [xx,xy,yy,ht'] at h
  unfold G
  linarith only [h]

theorem range_Q (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) : 0 ≤ Q M N A ∧ Q M N A ≤ 2*P M N A A := by
  have hp := gram hr hm hn hs ha hs ha 1 0 1 (by norm_num)
  have hm' := gram hr hm hn hs ha hs ha 1 0 (-1) (by norm_num)
  unfold G at hp hm'
  rw [sum_Q hr hm hn hs ha]
  constructor <;> linarith only [hp,hm']

def diff (M N A B : ChannelLaw) := P M N A A + P M N B B - 2*P M N A B

theorem compare_Q (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (ht : safe τ) (hb : Calibrated τ B)
    {u : ℝ} (ha' : Q M N A ≤ u) (hb' : Q M N B ≤ u) :
    Q M N A ≤ Q M N B + 0.0002 * u + 2 * diff M N A B / 0.0002 := by
  have h₁ := gram hr hm hn hs ha ht hb 1 (-1) (-1) (by norm_num)
  have h₂ := gram hr hm hn hs ha ht hb 0.9999 (-1.0001) 1 (by norm_num)
  have h₃ := gram hr hm hn hs ha ht hb 1 (-1) 1 (by norm_num)
  unfold G at h₁ h₂ h₃
  rw [sum_Q hr hm hn hs ha] at ha' ⊢
  rw [sum_Q hr hm hn ht hb] at hb' ⊢
  unfold diff
  rw [show (0.0002:ℝ) = 1/5000 by norm_num,div_div_eq_mul_div]
  norm_num at h₁ h₂ h₃ ⊢
  linarith only [ha',hb',h₁,h₂,h₃]

#print axioms compare_Q
end Response.SAT.Reflection.Ray
