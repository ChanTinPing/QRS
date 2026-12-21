module

public import TrueFourCycleIndependentOffThickGramScale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Actual occupied signed gradient ℓ¹ bound on the strengthened
physical prefix. It is not a max-entry bound over all pairs. -/
theorem off_thick_actual_gradient_scale {a : ℝ} (ha : 0<a) (haη : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ r i G,offThickPhysicalGuard N r a i G →
      ∀ base, (∑ e∈G.toFinset,|ordinaryPhysicalGradient N base (nativeDegreeScale N/(N:ℝ)) G e|) ≤
        1000*(N:ℝ)^(2+1/500:ℝ)/(sharedBFLD N i)^(1/4:ℝ) := by
  filter_upwards [off_thick_actual_matrix_envelope ha haη,off_thick_actual_square_scale ha haη,
    eventually_ge_atTop (12:ℕ)] with N hMat hOff hN
  intro r i G hg base
  let h := sharedBFLD N i
  let H := Real.sqrt h
  let p := sharedBFLp N i
  let d := (N:ℝ)*p
  let U := (N:ℝ)^(1/1000:ℝ)
  let Q := degreeGateModelQ h 1
  let W := offThickNominalMatrix N i G base
  let R := offThickPhysicalDirections N G
  let M := ∑ u,((R u).card:ℝ)
  have hi : i≤lowerCommonSteps N := hg.2.1.1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh1 := (native_moving_stripe_pointwise N hN i hi).1
  have hh := zero_lt_one.trans_le hh1
  have hH : 1≤H := Real.one_le_sqrt.mpr hh1
  have hHp := zero_lt_one.trans_le hH
  have hU : 1≤U := Real.one_le_rpow hN1 (by norm_num)
  have hp := longInjective_density_pos hN hi
  have hd : 0≤d := by unfold d; positivity
  have hd' : d=√(N:ℝ)*H := by
    unfold H h
    change _=√(N:ℝ)*√((N:ℝ)*p^2)
    rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hN0.le]
  obtain ⟨hWS,hW0,hEntry,hRow,hDiag,_⟩ := hMat r i G hg base
  have hOff' (u w : Fin N) (hn : u≠w) : |(W^2) u w|≤U*H := hOff r i G hg base u w hn
  have hR (u : Fin N) : ((R u).card:ℝ)≤2*d := by
    have hAlias : ((R u).card:ℝ)=∑ v,prefixAdjacency G u v := by
      unfold R offThickPhysicalDirections
      rw [←Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro v _
      unfold prefixAdjacency
      split <;> norm_num
    exact hAlias.le.trans (hRow u)
  have hM' : M≤2*(N:ℝ)*d := by
    calc
      _ ≤ ∑ _u : Fin N,2*d := Finset.sum_le_sum fun u _=>hR u
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.1.2.1
  have hRaw := off_thick_physical_gradient_readout N i G base hGeo
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hQ1 : Q*H≤1 := by
    apply (le_div_iff₀ hHp).mp
    rw [one_div]
    exact degree_gate_model_q_le_inverse_sqrt hh
  have hGrad := off_thick_restricted_gradient_sum W Q hQ hWS hW0 R 4 (24*d) (U*H) (2*d)
    (by norm_num) (by positivity) (by positivity) (by positivity) hR hEntry hDiag hOff'
  have hF := off_thick_matrix_square_frobenius W (24*d) (U*H) hDiag hOff'
  simp only [Fintype.card_fin] at hF
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNorm := off_thick_gram_scalar_scale (N:ℝ) H U M Q hN1 hH hU hM0
    hQ hQ1 (by rwa [←hd'])
  dsimp only at hNorm
  rw [←hd'] at hNorm
  refine hRaw.trans (hGrad.trans ?_)
  refine le_trans ?_ (hNorm.trans_eq ?_)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF
        (mul_nonneg hM0 (by positivity)))) le_rfl) (pow_nonneg hQ 3)
  · have hU2 : U^2=(N:ℝ)^(1/500:ℝ) := by
      unfold U
      rw [←Real.rpow_mul_natCast hN0.le]
      congr 1
      norm_num
    have hH4 : √H=h^(1/4:ℝ) := by
      unfold H
      simp only [Real.sqrt_eq_rpow]
      rw [←Real.rpow_mul hh.le]
      congr 1
      norm_num
    rw [hU2,hH4]
    change 1000*(N:ℝ)^2*(N:ℝ)^(1/500:ℝ)/h^(1/4:ℝ)=_
    have hPow : (N:ℝ)^2*(N:ℝ)^(1/500:ℝ)=(N:ℝ)^(2+1/500:ℝ) := by
      rw [←Real.rpow_natCast (N:ℝ) 2,←Real.rpow_add hN0]
      norm_num
    rw [mul_assoc,hPow]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
