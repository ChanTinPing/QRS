module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_first_ordinary_scalar_rate (h P S B G : ℝ)
    (hh : 0<h) (hP : 0≤P) (hS : 0≤S) (hB : 0≤B) (hG : 0≤G) :
    let U := 2*P*S*(3*B/h+2*(6*B*G)*S*(B/h))
    let H := 2*B*(3+12*B*G)
    U≤H*P*(1+S)^2/h ∧
      2*S*((2*B/h)*U+B/h)≤(2*B*(1+S)/h)*(2*H*P*(1+S)^2/h+1) := by
  intro U H
  have hu : U≤H*P*(1+S)^2/h := by
    have hcmp := show S*(3+12*B*G*S)≤(3+12*B*G)*(1+S)^2 by
      nlinarith only [hS,show 0≤B*G by positivity,show 0≤B*G*S by positivity,sq_nonneg S]
    calc
      U = (2*B*P/h)*(S*(3+12*B*G*S)) := by dsimp [U]; ring
      _ ≤ (2*B*P/h)*((3+12*B*G)*(1+S)^2) := mul_le_mul_of_nonneg_left hcmp (by positivity)
      _ = _ := by dsimp [H]; ring

  refine ⟨hu,?_⟩
  have hz : 2*S*((2*B/h)*U+B/h)=(2*B*S/h)*(2*U+1) := by ring
  rw [hz]
  have h1 : 2*B*S/h≤2*B*(1+S)/h := by gcongr; linarith
  have h2 : 2*U+1≤2*H*P*(1+S)^2/h+1 := (add_le_add_right (mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤2 by norm_num)) 1).trans_eq (by ring)
  exact mul_le_mul h1 h2 (by dsimp [U]; positivity) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
