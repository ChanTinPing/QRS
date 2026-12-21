module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostSchedulePhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_edge_mass_schedule_arithmetic (N p C L : ℝ)
    (hN : 0<N) (hp : 0<p) (hC : 1≤C) (hL : 0<L) :
    let h := N*p^2
    let A := 100*C^2
    let D := 3*N*p
    let B := N*D
    let F := N^2*p*h/18
    let q := (√h)⁻¹
    let ζ := L/(√N*p)
    (C*q)^2≤A/h ∧
    (B*(C*q)/F)^2≤(√N*(A/(N^2*p^3)))^2 ∧
    B*(C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2≤(√N*(A*√L/(N*√(√N)*p)))^2 := by
  intro h A D B F q ζ
  obtain ⟨hJ,hE,hL'⟩:=degree_gate_physical_schedule_numbers N p C L hN hp hC hL
  refine ⟨?_,?_,?_⟩
  · change 4*(C*q)^2≤A/h at hJ
    linarith only [hJ,sq_nonneg (C*q)]
  · change N*(D*(C*q)/F)^2≤(A/(N^2*p^3))^2 at hE
    have h0 := mul_le_mul_of_nonneg_left hE hN.le
    convert h0 using 1
    · dsimp only [B]
      rw [show N*D*(C*q)/F=N*(D*(C*q)/F) by ring]
      ring
    · rw [mul_pow,sq_sqrt hN.le]
  · change 2*D*((C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2)≤(A*√L/(N*√(√N)*p))^2 at hL'
    have h0 : 0≤D*((C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2) := by
      dsimp [D,q,ζ,h]
      have hC0 : 0≤C := zero_le_one.trans hC
      positivity
    conv_rhs => rw [mul_pow,sq_sqrt hN.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL' hN.le)
    dsimp only [B]
    convert (mul_le_mul_of_nonneg_left (show D*((C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2)≤
      2*D*((C*q*ζ)*(C*q*N^2*p^2*h^2)/F^2) by linarith only [h0]) hN.le) using 1; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
