module

public import Response.ERLower.QRSColourHighWitness
@[expose] public section

/-! The high-information exterior factor, with explicit slack and no
optimizing over signs. The small variance enters twice, once as the
legitimate local witness and once through the true exterior product. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

private theorem sqrt_lower_mid {x : ℝ} (h0 : 0≤x) (h1 : x≤1) :
    0≤1-√(1-x) ∧ 1-√(1-x)≤x ∧ x-x*√(1-x)≤1-√(1-x) := by
  let r := √(1-x)
  have s0 : 0≤r := sqrt_nonneg _
  have s1 : r≤1 := (sqrt_le_left (by norm_num)).mpr (by linarith)
  have hs : r^2=1-x := sq_sqrt (sub_nonneg.mpr h1)
  have H : 0≤r^2*(1-r) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr s1)
  have HH : r^2≤r := by nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1)]
  change 0≤1-r ∧ 1-r≤x ∧ x-x*r≤1-r
  refine ⟨by linarith,by linarith,?_⟩
  rw [hs] at H
  nlinarith

theorem high_outside_point {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    √((1-x)*(1-y)) ≤
      1-(199/200:ℝ)*x-(199/200:ℝ)*y+51*(x*(1-x))+50*(y*(1-y)) := by
  have hx1 : x≤1 := by linarith
  have hy1 : y≤1 := by linarith
  obtain ⟨hA,hB,hC⟩ := sqrt_lower_mid hx hx1
  obtain ⟨hD,hE,hF⟩ := sqrt_lower_mid hy hy1
  have hab : (1-√(1-x))*(1-√(1-y))≤x*(1-x) :=
    (mul_le_mul hB hE hD hx).trans
      (mul_le_mul_of_nonneg_left (by linarith : y≤1-x) hx)
  have young (z : ℝ) (hz0 : 0≤z) (hz1 : z≤1) :
      z*√(1-z) ≤ z/200+50*(z*(1-z)) := by
    have hp : √(1-z)≤1/200+50*(1-z) := by
      nlinarith [sq_sqrt (show 0≤1-z by linarith),sq_nonneg (√(1-z)-1/100)]
    nlinarith only [mul_le_mul_of_nonneg_left hp hz0]
  rw [sqrt_mul (by linarith : 0≤1-x)]
  nlinarith only [hC,hF,hab,young x hx hx1,young y hy hy1]

theorem high_outside_average {X : Type} [Fintype X] {k : ℕ}
    (hk : 0<k) (μ : Probe.Law X) (P : X → Letter k) {a b : Fin k} (hab : a≠b)
    (hm : ∀ a, (254/255:ℝ)/k≤avg μ (fun x => (P x).p a))
    (he : ∀ a, avg μ (fun x => (P x).p a*(1-(P x).p a))≤(1/10000:ℝ)/k) :
    avg μ (fun x => highOutside (P x) a b) ≤ 1-(197/100:ℝ)/k := by
  have H (x : X) := high_outside_point ((P x).nn a) ((P x).nn b)
    (by linarith [distinct_colour_mass_nonneg (P x) hab])
  have h := Probe.mono μ H
  rw [Probe.add,Probe.add,avg_sub,avg_sub,avg_const,Probe.scale,
    Probe.scale,Probe.scale,Probe.scale] at h
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hnum : 0≤(2*(199/200:ℝ)*(254/255)-101*(1/10000)-(197/100))/k :=
    div_nonneg (by norm_num) hk'.le
  simp only [sub_div,mul_div_assoc] at hnum
  unfold highOutside
  linarith [hm a,hm b,he a,he b]

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.high_outside_average