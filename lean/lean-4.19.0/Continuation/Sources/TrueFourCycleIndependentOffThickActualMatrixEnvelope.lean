module

public import TrueFourCycleIndependentOffThickActualPrivateCalibration
public import TrueFourCycleLongInjectiveActualLinkWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Matrix Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

def offThickPhysicalGuard (N r : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  degreeGateStrongPrefix N r a i G ∧ offLongRootSharpGuard N i G

def offThickNominalMatrix (N i : ℕ) (G : Graph) (base : Offer) : Matrix (Fin N) (Fin N) ℝ :=
  let r := degreeGateModelQ (sharedBFLD N i) 1
  signedCenter (fun u w=>nativePrefixGradientField N G base u w/r) (nativeDegreeScale N/(N:ℝ)/r)

/-- Physical thick W² has a cancellation for all distinct endpoints,
including nonlive endpoint pairs. It uses both actual sharp degrees
and actual sharp codegrees on the same prefix guard. -/
theorem off_thick_actual_matrix_envelope {a : ℝ} (ha : 0<a) (haη : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ r i G,offThickPhysicalGuard N r a i G →
      let h := sharedBFLD N i
      let p := sharedBFLp N i
      let d := (N:ℝ)*p
      let X := (N:ℝ)^offLongRootV
      let δ := longInjectiveDelta N i
      let ε := δ+longInjectiveDegreeRelative N i+1/(N:ℝ)
      ∀ base,
      let W := offThickNominalMatrix N i G base
      W.transpose=W ∧ (∀ u,W u u=0) ∧ (∀ u v,|W u v|≤4) ∧
      (∀ u : Fin N,(∑ v,prefixAdjacency G u v)≤2*d) ∧
      (∀ u,|(W^2) u u|≤24*d) ∧
      (∀ u v,u≠v→|(W^2) u v|≤3*ε*h+2*p+28*(1001*X^3*δ)*h) := by
  filter_upwards [off_thick_actual_private_sharp_calibration ha haη,off_long_root_actual_clock_numbers,
    eventually_longInjective_actual_window_rate 0 10 (by norm_num) offLongRootV
      (by norm_num [offLongRootV,longInjectiveGradGain,terminalUniformDegreeExponent,
        terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM])
      (by norm_num [offLongRootV,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,
        longInjectiveSlack,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]),
    eventually_ge_atTop (12:ℕ)] with N hCal hNum hRate hN
  intro r i G hg h p d X δ ε base W
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  have hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G := hg.2.1
  obtain ⟨hi,hz,hStripe⟩ := (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hSharp
  have hDegree : ¬longInjectiveDegreeBad N z := hg.2.2
  obtain ⟨hInd,hD0,hD1,_,_,_,_⟩ := hRate i hi
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 := zero_lt_one.trans_le hN1
  have hp := longInjective_density_pos hN hi
  have hp1 := longInjective_p_le_one (i:=i) hN
  obtain ⟨h1,hδ,hδ1,hX,_,_,_,hInv,hSmall,_⟩ := hNum i hi
  change 0≤δ at hδ
  have hh := zero_lt_one.trans_le h1
  let Q := degreeGateModelQ h 1
  let c := nativeDegreeScale N/(N:ℝ)/Q
  let A := prefixAdjacency (N:=N) G
  let M (u v : Fin N) := nativePrefixGradientField N G base u v/Q
  let D := 1001*X^3*δ
  have hQ : 0<Q := by unfold Q degreeGateModelQ; positivity
  have hdc : 0≤c := by unfold c nativeDegreeScale; positivity
  have hD : 0≤D := by unfold D; positivity
  have hD1' : D≤1 := by
    have hS := mul_le_mul_of_nonneg_right (one_le_pow₀ hX (n:=2))
      (show 0≤1000*X^3*δ by positivity)
    unfold D
    nlinarith only [hSmall,hS]
  have hShift := native_center_relative_shift_of_nominal hN0 hp h1 (show h=(N:ℝ)*p^2 by rfl)
    (show 0≤(0:ℝ) by norm_num)
    (by simp [nativeDegreeScale] : |nativeDegreeScale N/(N:ℝ)-Real.sqrt ((N:ℝ)/2)/(N:ℝ)|≤
      0*(Real.sqrt ((N:ℝ)/2)/(N:ℝ)))
  have hShift' : |c-p|≤X^3*δ*p := by
    change |c-p|≤(2*0+1/(2*h))*p at hShift
    refine hShift.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    have hX3 : 1≤X^3 := one_le_pow₀ hX
    have hI : 1/(2*h)≤1/h := div_le_div_of_nonneg_left (by norm_num) hh (by linarith)
    linarith only [hI,hInv,le_mul_of_one_le_left hδ hX3]
  have hMu (u v : Fin N) : |M u v-A u v|≤1000*X^3*δ*A u v := by
    by_cases heq : u=v
    · subst v; simp [M,A,nativePrefixGradientField,prefixAdjacency]
    by_cases he : canonicalEdge u.val v.val∈G
    · let e := canonicalEdge u.val v.val
      have H := hCal i G hg.1.1 hSharp base e (List.mem_toFinset.mpr he)
      have hM : M u v-A u v=(nativePrefixGradientField N G base u v-Q)/Q := by
        simp [M,A,prefixAdjacency,heq,he,sub_div,hQ.ne']
      rw [hM,abs_div,abs_of_pos hQ]
      apply (div_le_iff₀ hQ).mpr
      simpa [nativePrefixGradientField,heq,e,A,prefixAdjacency,he,Q,mul_comm,mul_assoc,mul_left_comm] using H
    · have he' : canonicalEdge (canonicalEdge u.val v.val).1 (canonicalEdge u.val v.val).2∉G := by
        simpa [canonicalEdge] using he
      simp [M,A,nativePrefixGradientField,prefixAdjacency,heq,he,degreeGatePhysicalRootPay,he']
  have hp' : 0≤p := hp.le
  have hDiff (u v : Fin N) : |W u v-signedCenter A p u v|≤D*(A u v+p) := by
    by_cases hEq : u=v
    · subst v
      simp [W,offThickNominalMatrix,signedCenter,nativePrefixGradientField,A,prefixAdjacency,mul_nonneg hD hp']
    · have h : W u v-signedCenter A p u v=(M u v-A u v)-(c-p) := by
        simp only [W,offThickNominalMatrix,signedCenter,ite_eq_right hEq,M,c]
        ring
      rw [h]
      have ht := abs_add_le (M u v-A u v) (-(c-p))
      rw [abs_neg] at ht
      refine ht.trans ((add_le_add (hMu u v) hShift').trans ?_)
      have hAp : 0≤A u v := by unfold A prefixAdjacency; split <;> norm_num
      unfold D
      nlinarith only [mul_nonneg (show 0≤X^3*δ by positivity) hAp,
        mul_nonneg (show 0≤X^3*δ by positivity) hp.le]
  have hDegree' (u : Fin N) : |(degree G u.val:ℝ)-((N:ℝ)-1)*p|≤
      longInjectiveDegreeRelative N i*d := by
    have HU := not_le.mp (fun h=>hDegree ⟨hi,u.val,mem_range.mpr u.isLt,h⟩)
    have hEq : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by
      rw [Nat.cast_sub (show 1≤N by omega),Nat.cast_one]
    change |(degree G u.val:ℝ)/p-((N-1:ℕ):ℝ)|<_ at HU
    rw [hEq] at HU
    have H := mul_le_mul_of_nonneg_right HU.le hp.le
    have H' : |(degree G u.val:ℝ)-((N:ℝ)-1)*p| =
        |(degree G u.val:ℝ)/p-((N:ℝ)-1)| * p := by
      calc
        _ = |((degree G u.val:ℝ)/p-((N:ℝ)-1))*p| :=
          congrArg abs (by simp only [sub_mul, div_mul_cancel₀ _ (show p ≠ 0 from hp.ne')])
        _ = _ := by rw [abs_mul,abs_of_pos hp]
    rw [H']
    refine H.trans ?_
    change longInjectiveDegreeThreshold N i*p ≤
      ((longInjectiveDegreeThreshold N i+1)/(N:ℝ))*((N:ℝ)*p)
    calc
      _ ≤ (longInjectiveDegreeThreshold N i+1)*p :=
        mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = _ := by field_simp [hN0.ne']
  obtain ⟨hNo,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.1.2.1
  have hCanon : Canonical G := fun e he=>(hGeo e he).1
  have hFinite : ∀ e∈G,e.2<N := fun e he=>(hGeo e he).2
  have hRaw (u v : Fin N) (hn : u≠v) : |signedSquare A u v-h|≤δ*h := by
    rw [show signedSquare A u v=((allPairWedges (physicalCompleteOffers N) G
      (canonicalEdge u.val v.val)).card:ℝ) from prefixAdjacency_square G hn]
    exact longInjective_actual_all_pair hN z hi hz hStripe u v hn
  have hRow (u : Fin N) : (∑ v,A u v)≤2*d := by
    rw [show (∑ v,A u v)=(degree G u.val:ℝ) from prefixAdjacency_row G hNo hCanon hFinite u]
    have H := (abs_le.mp (hDegree' u)).2
    have hD' := mul_le_mul_of_nonneg_right hD1 (show 0≤d by positivity)
    dsimp only [d] at H hD' ⊢
    nlinarith only [H,hD',hp.le,mul_nonneg hN0.le hp.le]
  have hCode (u v : Fin N) (huv : u≠v) : signedSquare A u v≤2*(N:ℝ)*p^2 := by
    rw [mul_assoc]
    change _≤2*h
    linarith only [(abs_le.mp (hRaw u v huv)).2,mul_le_mul_of_nonneg_right hδ1 hh.le]
  have hCent (u v : Fin N) (huv : u≠v) :
      |signedSquare (signedCenter A p) u v|≤3*ε*h+2*p := by
    have hInvN : 0≤1/(N:ℝ) := by positivity
    have hε : δ≤ε := by unfold ε; linarith only [hD0,hInvN]
    have hε' : longInjectiveDegreeRelative N i≤ε := by unfold ε; linarith only [hδ,hInvN]
    have hRight : (∑ j,A j v)=(degree G v.val:ℝ) := by
      simp_rw [show ∀ j,A j v=A v j from fun j=>prefixAdjacency_symm G j v]
      exact prefixAdjacency_row G hNo hCanon hFinite v
    have hCP : |signedSquare A u v-(N:ℝ)*p^2|≤ε*((N:ℝ)*p^2) :=
      (hRaw u v huv).trans (mul_le_mul_of_nonneg_right hε hh.le)
    have hL : |(∑ j,A u j)-((N:ℝ)-1)*p|≤ε*((N:ℝ)*p) := by
      rw [show (∑ j,A u j)=(degree G u.val:ℝ) from prefixAdjacency_row G hNo hCanon hFinite u]
      exact (hDegree' u).trans (mul_le_mul_of_nonneg_right hε' (mul_nonneg hN0.le hp.le))
    have hR : |(∑ j,A j v)-((N:ℝ)-1)*p|≤ε*((N:ℝ)*p) := by
      rw [hRight]
      exact (hDegree' v).trans (mul_le_mul_of_nonneg_right hε' (mul_nonneg hN0.le hp.le))
    have H := signedSquare_centered_offdiag A p huv hp.le
      (by simpa only [Fintype.card_fin,mul_assoc] using hCP)
      (by simpa only [Fintype.card_fin,mul_assoc] using hL)
      (by simpa only [Fintype.card_fin,mul_assoc] using hR)
      (by unfold A prefixAdjacency; split <;> norm_num)
    simpa only [Fintype.card_fin,mul_assoc,h,sharedBFLD] using H
  have hSym : W.transpose=W := by
    ext u v
    change W v u=W u v
    by_cases h : u=v
    · subst v
      rfl
    · have hC : canonicalEdge v.val u.val=canonicalEdge u.val v.val := by
        unfold canonicalEdge
        rw [min_comm v.val u.val,max_comm v.val u.val]
      simp only [W,offThickNominalMatrix,signedCenter,nativePrefixGradientField,
        ite_eq_right h,ite_eq_right (Ne.symm h),hC]
  have hZero (u : Fin N) : W u u=0 := by
    simp [W,offThickNominalMatrix,signedCenter,nativePrefixGradientField]
  have hAbs (u v : Fin N) : |W u v|≤2*(A u v+p) := by
    have hE : |signedCenter A p u v|≤A u v+p := by
      by_cases he : u=v
      · simp [signedCenter,he,A,prefixAdjacency,hp']
      · rw [signedCenter,ite_eq_right he]
        have hA : 0≤A u v := by unfold A prefixAdjacency; split <;> norm_num
        simp only [sub_zero]
        simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg hA,abs_of_nonneg hp'] using abs_add_le (A u v) (-p)
    have H := abs_sub_le (W u v) (signedCenter A p u v) 0
    simp only [sub_zero] at H
    have hA : 0≤A u v+p := by unfold A prefixAdjacency; split <;> positivity
    exact H.trans (by linarith only [hE,hDiff u v,mul_le_mul_of_nonneg_right hD1' hA])
  have hEntry (u v : Fin N) : |W u v|≤4 := by
    refine (hAbs u v).trans ?_
    have hA : A u v≤1 := by unfold A prefixAdjacency; split <;> norm_num
    linarith
  have hDiag (u : Fin N) : |(W^2) u u|≤24*d := by
    rw [pow_two,Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ ∑ j,(2*(A u j+p))*4 := Finset.sum_le_sum
        (fun v _=>mul_le_mul (hAbs u v) (hEntry v u) (abs_nonneg _) ((abs_nonneg _).trans (hAbs u v)))
      _ = 8*((∑ j,A u j)+d) := by
        simp_rw [show ∀ a : ℝ,2*(a+p)*4=8*(a+p) by intro; ring]
        rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hRow u]
  exact ⟨hSym,hZero,hEntry,hRow,hDiag,fun u v huv=>by
    refine (off_thick_weighted_square_offdiag G W p D (3*ε*h+2*p) hp.le hD hD1' hDiff (by simpa only [d,mul_assoc] using hRow) hCode hCent u v huv).trans_eq ?_
    change _ + 28*D*(N:ℝ)*p^2 = _ + 28*D*((N:ℝ)*p^2)
    rw [mul_assoc (28*D)]⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
