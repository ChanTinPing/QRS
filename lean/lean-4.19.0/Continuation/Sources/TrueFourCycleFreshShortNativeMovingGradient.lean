module

public import TrueFourCycleFreshShortActualAverageDegree
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_short_native_moving_gradient
    (N i : ℕ) (G : Graph) (hN : 12≤N) (hg : offDeepWheelGood N i G)
    (Q : Fin N→Fin N→ℝ) (c r δ : ℝ) (hc : 0≤c) (hr : 0<r)
    (hδ : 0≤δ ∧ δ≤1) :
    let p := sharedBFLp N i
    let h := sharedBFLD N i
    let ζ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    let ε := 3*ζ+2/h
    0<p → p≤1 → 1≤h → 0≤ζ → ζ+1/h≤1/4 →
    r*Real.sqrt h≤1 → |c/r-p|≤δ*p →
    (∀ x y : Fin N, |Q x y-r*prefixAdjacency G x y|≤δ*r*prefixAdjacency G x y) →
    ∀ x y : Fin N,|signedGradient (signedCenter Q c) x y|≤
      12^4*Real.sqrt (N:ℝ)*(3*ε+28*δ+(14+2*p)/h) := by
  intro p h ζ ε hp hp1 hh hz hSmall hR hShift hQ x y
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : 0<(N:ℝ) := by linarith
  have hh0 : 0<h := by linarith
  have hE : 0≤ε ∧ ε≤1 := by
    unfold ε
    constructor
    · exact add_nonneg (mul_nonneg (by norm_num) hz) (div_nonneg (by norm_num) hh0.le)
    · have hInv := one_div_nonneg.mpr hh0.le
      rw [show 2/h=2*(1/h) by ring]
      linarith only [hSmall,hInv]
  have hMass : (∑ x : Fin N,offFreshAdjRow (prefixAdjacency G) x)/(N:ℝ)=((N:ℝ)-1)*p :=
    off_fresh_actual_average_degree_mass N i G (by omega) hg.1.1.2.1
  have hD (x : Fin N) :
      |(∑ y,prefixAdjacency G x y)-((N:ℝ)-1)*p|≤ε*((N:ℝ)*p) := by
    have hh := off_fresh_short_native_degrees_moving N i G hN hg hh0 hz hSmall x
    change |(∑ y,prefixAdjacency G x y)-(∑ x : Fin N,offFreshAdjRow (prefixAdjacency G) x)/(N:ℝ)|≤
      ε*((∑ x : Fin N,offFreshAdjRow (prefixAdjacency G) x)/(N:ℝ)) at hh
    rw [hMass] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hp.le]) hE.1)
  have hEP : ζ≤ε := by unfold ε; nlinarith only [hz,div_nonneg (by norm_num : 0≤(2:ℝ)) hh0.le]
  have hOff (x y : Fin N) (hne : x≠y) :
      |signedSquare (prefixAdjacency G) x y-h|≤ε*h :=
    (off_fresh_short_native_all_pair_gram_moving N i G hN hg x y hne).trans
      (mul_le_mul_of_nonneg_right hEP hh0.le)
  have hRow (x : Fin N) : (∑ y,prefixAdjacency G x y)≤2*(N:ℝ)*p := by
    have hB := mul_le_mul_of_nonneg_right hE.2 (mul_nonneg hN0.le hp.le)
    nlinarith only [(abs_le.mp (hD x)).2,hB,hp.le]
  have hCode (x y : Fin N) (hne : x≠y) :
      signedSquare (prefixAdjacency G) x y≤2*(N:ℝ)*p^2 := by
    have hB := mul_le_mul_of_nonneg_right hE.2 hh0.le
    rw [mul_assoc]
    change signedSquare (prefixAdjacency G) x y≤2*h
    linarith only [(abs_le.mp (hOff x y hne)).2,hB]
  have hCent (x y : Fin N) (hne : x≠y) :
      |signedSquare (signedCenter (prefixAdjacency G) p) x y|≤
        3*ε*(Real.sqrt h)^2+2*p := by
    rw [Real.sq_sqrt hh0.le]
    have hRight : (∑ z,prefixAdjacency G z y)=(∑ z,prefixAdjacency G y z) := by
      apply Finset.sum_congr rfl
      intro z _
      exact prefixAdjacency_symm G z y
    simpa [h,p,sharedBFLD,mul_assoc] using
      signedSquare_centered_offdiag (prefixAdjacency G) p hne hp.le
        (by simpa [h,sharedBFLD,mul_assoc] using hOff x y hne)
        (by simpa only [Fintype.card_fin,mul_assoc] using hD x)
        (by rw [hRight]; simpa only [Fintype.card_fin,mul_assoc] using hD y)
        (by unfold prefixAdjacency; split <;> norm_num)
  let M := fun x y=>Q x y/r
  have hM (x y : Fin N) : |M x y-prefixAdjacency G x y|≤δ*prefixAdjacency G x y := by
    rw [show M x y-prefixAdjacency G x y=(Q x y-r*prefixAdjacency G x y)/r by
      unfold M; field_simp [hr.ne'],abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr ((hQ x y).trans_eq (by ring))
  have hM0 (x y : Fin N) : 0≤M x y := by
    have hA : 0≤prefixAdjacency G x y := by unfold prefixAdjacency; split <;> norm_num
    have hA' := mul_le_mul_of_nonneg_right hδ.2 hA
    linarith only [(abs_le.mp (hM x y)).1,hA']
  have hNH : Real.sqrt (N:ℝ)*Real.sqrt h=(N:ℝ)*p := by
    rw [show h=(N:ℝ)*p^2 by rfl,Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le,
      ←mul_assoc,Real.mul_self_sqrt hN0.le]
  have hg := prefixAdjacency_literal_weighted_gradient G M hp.le hp1 (div_nonneg hc hr.le)
    hδ.1 hδ.2 hE.1 (Real.one_le_sqrt.mpr hN1) (Real.one_le_sqrt.mpr hh)
    (Real.sq_sqrt hh0.le) hNH hr.le hR hM0 hM hShift hRow hCode hCent x y
  have hField : (fun x y=>r*M x y)=Q := by funext x y; unfold M; field_simp [hr.ne']
  have hc' : r*(c/r)=c := by field_simp [hr.ne']
  rwa [hField,hc',Real.sq_sqrt hh0.le] at hg

end
end JSP960.TrueFourCycle
