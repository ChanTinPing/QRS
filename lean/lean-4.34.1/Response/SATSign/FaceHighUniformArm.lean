module

public import Response.SATSign.FaceHighArmNear
public import Response.SATModel.UniformArm
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SATModel.Field
open scoped RealInnerProductSpace

theorem armHit_dist_spectrum {P Q : Law} (hp : Alive P) (hq : Alive Q) :
    realReadDist P Q armHit=‖spectrum P-spectrum Q‖^2 := by
  let z := spectrum P-spectrum Q
  have H := coord_inner z z
  rw [real_inner_self_eq_norm_sq] at H
  have H' : HasSum (fun n:ℕ=>(realReadMoment P armHit (n+1)-realReadMoment Q armHit (n+1))^2/((n:ℝ)+1))
      (‖z‖^2) := by
    refine H.congr_fun fun n=>?_
    simp only [z,coord_sub,spectrum_coord hp,spectrum_coord hq,realReadMoment,armHit,pow_two]
  exact H'.tsum_eq

theorem highPriorCoefficient_uniformArm {d : ℝ} {P : Law} (he : Mesh.Accurate)
    (hd : d∈Rates) (hp : P∈Response.SATModel.Field.Box) {t : ℕ} (ht : 1≤t) (ht' : t≤25) :
    |highPriorCoefficient (Response.SAT.armPrior d P) (Response.SAT.armPrior d P) t-
      highPriorCoefficient Mesh.surrogate Mesh.surrogate t|≤259/10000000 := by
  obtain ⟨hAlive,hMean,hNear⟩ := Mesh.uniform_arm he hd hp
  rw [arm_warning] at hAlive hMean hNear
  have hm : lawMoment (Response.SAT.armPrior d P) 1≤31/100 := by
    change Response.SATModel.moment (Response.SAT.armPrior d P) 1≤31/100
    linarith only [hMean]
  have H := highPriorCoefficient_near hAlive Mesh.surrogate_alive hm ht ht'
  rw [armHit_dist_spectrum hAlive Mesh.surrogate_alive, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at H
  exact H.trans ((mul_le_mul_of_nonneg_left hNear (by norm_num)).trans (by norm_num))

#print axioms highPriorCoefficient_uniformArm

end Response.SATSign
