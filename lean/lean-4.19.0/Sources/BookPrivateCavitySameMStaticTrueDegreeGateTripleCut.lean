module

public import BookPrivateCavitySameMStaticTrueDegreeGateTripleTemplate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter Real
open scoped BigOperators Classical Topology
noncomputable section

theorem degree_gate_early_cut_le_shared (N : ℕ) (hN : 12≤N) :
    BookSingleSurvival.IntegerCut.actualCut (1/7) N ≤ lowerCommonSteps N := by
  change BookSingleSurvival.IntegerCut.actualCut (1/7) N ≤ BookSingleSurvival.IntegerCut.actualCut sharedCutEta N
  have hN' : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hP : polynomialTarget sharedCutEta N≤polynomialTarget (1/7) N :=
    Real.rpow_le_rpow_of_exponent_le hN' (by norm_num [sharedCutEta])
  unfold BookSingleSurvival.IntegerCut.actualCut chosenCut
  apply Nat.floor_mono
  have hM : (0:ℝ)≤N.choose 2 := by positivity
  nlinarith only [mul_nonneg (sub_nonneg.mpr hP) hM]

theorem degree_gate_actual_triple_cut {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (r : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let h := BookSingleSurvival.IntegerCut.actualCut (1/7) N
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => if degreeGateTripleLarge N r G then (1:ℝ) else 0)
        h 0 (physicalCompleteGraph N)
          ≤ (1+2*(N:ℝ)^(-c))*2^(3*r:ℕ)*(N:ℝ)^(3-(r:ℝ)/14) := by
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3*r+1:ℝ)
  filter_upwards [degree_gate_host_template_mean hc hca hcw hcm 1,
    eventually_ge_atTop (12:ℕ),hLog] with N hM hN hLog
  dsimp only [Function.comp_apply] at hLog
  intro h
  let E := degreeGateTripleTemplate r
  let good := t4ActualGood N a
  let f : Graph → ℝ := fun G => if degreeGateTripleLarge N r G then 1 else 0
  have hO := guardedHostMean_mono (physicalCompleteOffers N) good f
    (degreeAuxTemplateCount (univ.filter Function.Injective) (degreeAuxPhysicalMotif (v:=r+2) E))
    (degree_gate_triple_large_count N r) h 0 (physicalCompleteGraph N)
  have hC : (E.card : ℝ)≤1*(Real.log (N:ℝ))^2 := by
    rw [degree_gate_triple_template_card]
    push_cast
    have hr : (0:ℝ)≤r := by positivity
    nlinarith only [hLog, sq_nonneg (3*(r:ℝ)),
      mul_nonneg (sub_nonneg.mpr hLog) (show 0≤Real.log (N:ℝ)+(3*(r:ℝ)+1) by linarith)]
  have hA := hM h (degree_gate_early_cut_le_shared N hN) (r+2) E
    (degree_gate_triple_template_legal r) hC
  refine (hO.trans hA).trans ?_
  let x : ℝ := N
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  let p := degreeAuxMass N h/degreeAuxMass N 0
  have hp : 0<p := (aux_cut_log N h hN (degree_gate_early_cut_le_shared N hN)).1
  have hP : p≤2*x^(-(5:ℝ)/14) := by
    have hg := (integer_cut_polynomial_corridor (show (0:ℝ)≤1/7 by norm_num)
      (show (1:ℝ)/7≤1/2 by norm_num) hN).2.1
    have hSame : p = actualFraction (1/7) N := by
      dsimp [p, h, degreeAuxMass, actualFraction, residualFraction]
      ring
    rw [hSame]
    change _≤2*x^((1:ℝ)/7)/x^((1:ℝ)/2) at hg
    rw [mul_div_assoc,←Real.rpow_sub hx,show (1:ℝ)/7-1/2= -5/14 by norm_num] at hg
    exact hg
  change (1+2*x^(-c))*x^(r+2+1)*p^(E.card:ℝ) ≤ _
  rw [degree_gate_triple_template_card,Real.rpow_natCast]
  calc
    _ ≤ (1+2*x^(-c))*x^(r+2+1)*(2*x^(-(5:ℝ)/14))^(3*r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hP _) (by positivity)
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hx.le,←Real.rpow_natCast x,
        mul_assoc,←mul_assoc (x ^ _) (2 ^ _) (x ^ _),mul_comm (x ^ _) (2 ^ _),
        mul_assoc,←Real.rpow_add hx]
      change _ = (1+2*x^(-c))*2^(3*r:ℕ)*x^(3-(r:ℝ)/14)
      push_cast
      have he : (r:ℝ)+2+1+(-5/14)*(3*(r:ℝ)) = 3-(r:ℝ)/14 := by ring
      rw [he]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
