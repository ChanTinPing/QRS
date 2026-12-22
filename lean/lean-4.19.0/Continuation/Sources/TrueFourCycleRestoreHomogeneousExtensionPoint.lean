module

public import TrueFourCycleRestoreHomogeneousMissing
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.RemovalTerminalLaw
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline intervalIntegral
open scoped BigOperators Classical
noncomputable section

theorem restore_homogeneous_amplitude_bounded (D : ℝ) (hD : 0<D) :
    0≤restoreHomogeneousDiamondAmplitude D ∧ restoreHomogeneousDiamondAmplitude D≤2 := by
  unfold restoreHomogeneousDiamondAmplitude
  let Q := benchmark D 1
  have hQ := restore_benchmark_unit_bounded D 1 hD zero_le_one
  have hCont : ContinuousOn (fun t : ℝ=>t*benchmark D t) (Set.Icc (0:ℝ) 1) := by
    apply continuous_id.continuousOn.mul
    unfold benchmark
    exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ=>1+2*D*s))).continuousOn.inv₀
      (fun s hs=>Real.sqrt_ne_zero'.mpr (by dsimp only; nlinarith only [mul_nonneg hD.le hs.1]))
  have hI : ∫ t in (0:ℝ)..1,t*benchmark D t≤1 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      (hCont.intervalIntegrable_of_Icc zero_le_one) (_root_.intervalIntegrable_const (c:=(1:ℝ)))
      (fun t ht=>by
        exact (mul_le_mul ht.2 (restore_benchmark_unit_bounded D t hD ht.1).2
          (restore_benchmark_unit_bounded D t hD ht.1).1.le zero_le_one).trans_eq (mul_one _))
    simpa using h
  have h0 : 0≤∫ t in (0:ℝ)..1,t*benchmark D t :=
    intervalIntegral.integral_nonneg zero_le_one
      (fun t ht=>mul_nonneg ht.1 (restore_benchmark_unit_bounded D t hD ht.1).1.le)
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul (pow_le_pow_left₀ hQ.1.le hQ.2 4)
    (mul_le_mul_of_nonneg_left hI (by norm_num)) (by positivity) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem restore_homogeneous_extension_missing_bound (n : ℕ) (v : HigherOffTuple n) (g : Graph)
    (hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2)
    (F : Finset Edge) (hF : restoreRimSeed g v.1 v.2.1 v.2.2.1 v.2.2.2=F)
    (hD : 1≤lowerCommonD n)
    (hb : nativePrefixMeanDensity n g∈Set.Icc (0:ℝ) 1)
    (hbQ : nativePrefixMeanDensity n g≤2*benchmark (lowerCommonD n) 1) :
    |restoreHomogeneousAxisTerm n g v.1 v.2.1 v.2.2.1 v.2.2.2|≤
      22*(nativePrefixMeanDensity n g)^((univ\higherOffCellLive v F).card) := by
  let a := v.1
  let b := v.2.1
  let c := v.2.2.1
  let d := v.2.2.2
  let δ := nativePrefixMeanDensity n g
  have hδ0 : 0 ≤ δ := hb.1
  let D := lowerCommonD n
  let Q := benchmark D 1
  let A : Fin n→Fin n→ℝ := prefixAdjacency g
  let R := higherOffCellLive v F
  let S (i : Fin 4) := nativeRimEdges a b c d i
  let Y (i : Fin 4) := (if S i∈g then Q else 0)-δ
  let X (a b : Fin n) := Q*signedCenter A (δ/Q) a b
  let C := restoreHomogeneousSingleGate D δ
  let m := (univ\R).card
  have hD0 : 0<D := by change 1≤D at hD; linarith
  have hQ := restore_benchmark_unit_bounded D 1 hD0 zero_le_one
  have hP (i : Fin 4) : i∈R↔S i∈g := by
    constructor
    · intro hi
      have hM : S i∈restoreRimSeed g a b c d := hF.symm ▸ (mem_filter.mp hi).2
      exact List.mem_toFinset.mp (Finset.mem_of_mem_filter _ hM)
    · intro hi
      have hM : S i∈restoreRimSeed g a b c d := by
        unfold restoreRimSeed JSP960.BookJointSurvival.within
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr hi,restore_rim_endpoints_in_labels v i⟩
      exact mem_filter.mpr ⟨mem_univ _,hF ▸ hM⟩
  have hY0 (i : Fin 4) (hi : i∉R) : Y i=-δ := by simp [Y,(not_congr (hP i)).mp hi]
  have hY1 (i : Fin 4) : |Y i|≤1 := by
    by_cases h : S i∈g
    · simp only [Y,ite_eq_left h]
      exact abs_le.mpr ⟨by linarith [hQ.1,hb.2],by linarith [hQ.2,hb.1]⟩
    · simpa only [Y,δ,ite_eq_right h,zero_sub,abs_neg,abs_of_nonneg hb.1] using hb.2
  have hA (u w : Fin n) (h : u≠w) :
      A u w=if edge u.val w.val∈g then 1 else 0 := by
    simp [A,prefixAdjacency,h,canonicalEdge,edge]
    exact if_congr Iff.rfl rfl rfl
  have hX (u w : Fin n) (h : u≠w) :
      X u w=(if edge u.val w.val∈g then Q else 0)-δ := by
    unfold X signedCenter
    rw [ite_eq_right h,hA u w h,sub_zero,mul_sub,←mul_div_assoc,mul_div_cancel_left₀ _ (show Q ≠ 0 from hQ.1.ne')]
    split <;> ring
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have hX₁ : X a d=Y 3 := by
    rw [hX a d had]
    simp [Y,S,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have hX₂ : X d c=Y 2 := by
    rw [hX d c hcd.symm]
    simp [Y,S,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have hX₃ : X c b=Y 1 := by
    rw [hX c b hbc.symm]
    simp [Y,S,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have hX₄ : X b a=Y 0 := by
    rw [hX b a hab.symm]
    simp [Y,S,nativeRimEdges,edge_comm]
    exact if_congr Iff.rfl rfl rfl
  have hBound := restore_single_gate_scalar_bound D δ hD0 hb.1 hbQ
  have hO : (2*D)^(-1/2:ℝ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by change 1≤D at hD; linarith) (by norm_num)
  have hC : |C|≤10 := hBound.trans (by
    have hQ' : Q^2≤1 := by simpa using pow_le_pow_left₀ hQ.1.le hQ.2 2
    nlinarith only [mul_le_mul hQ' hO (Real.rpow_nonneg (by positivity) _) (by norm_num)])
  have hLeft : |restoreSingleGateActualAxis n g a b c d|≤10*δ^m := by
    change |C*restoreTWeight A a b c*(X a d*X d c)|≤_
    unfold restoreTWeight
    rw [hA a b hab,hA b c hbc,hA a c hac,hX₁,hX₂]
    by_cases h₀ : edge a.val b.val∈g <;> by_cases h₁ : edge b.val c.val∈g <;>
      by_cases h₂ : edge a.val c.val∈g <;> simp only [h₀,h₁,h₂,ite_true,ite_false,zero_mul,mul_zero,mul_one,abs_zero]
    · rw [abs_mul,mul_comm (Y 3) (Y 2)]
      exact mul_le_mul hC (restore_one_axis_passive_pair_missing R δ hb Y hY1 hY0
        ((hP 0).mpr h₀) ((hP 1).mpr h₁)) (abs_nonneg _) (by norm_num)
    all_goals positivity
  have hRight : |restoreSingleGateActualAxis n g c d a b|≤10*δ^m := by
    change |C*restoreTWeight A c d a*(X c b*X b a)|≤_
    unfold restoreTWeight
    rw [hA c d hcd,hA d a had.symm,hA c a hac.symm,hX₃,hX₄]
    by_cases h₂ : edge c.val d.val∈g <;> by_cases h₃ : edge d.val a.val∈g <;>
      by_cases h₁ : edge c.val a.val∈g <;> simp only [h₁,h₂,h₃,ite_true,ite_false,zero_mul,mul_zero,mul_one,abs_zero]
    · rw [abs_mul,mul_comm (Y 1) (Y 0)]
      exact mul_le_mul hC (restore_other_axis_passive_pair_missing R δ hb Y hY1 hY0
        ((hP 2).mpr h₂) ((hP 3).mpr h₃)) (abs_nonneg _) (by norm_num)
    all_goals positivity
  have hJoint : |restoreHomogeneousDiamondAmplitude D*restoreChordAxisCount g a b c d|≤2*δ^m := by
    unfold restoreChordAxisCount
    split
    · rename_i h
      have hR : R=univ := eq_univ_of_forall (fun i=>(hP i).mpr (h.2 i))
      have hm : m=0 := by simp [m,hR]
      rw [hm,pow_zero,mul_one,mul_one,abs_of_nonneg (restore_homogeneous_amplitude_bounded D hD0).1]
      exact (restore_homogeneous_amplitude_bounded D hD0).2
    · simp; positivity
  change |(restoreSingleGateActualAxis n g a b c d+restoreSingleGateActualAxis n g c d a b)+
    restoreHomogeneousDiamondAmplitude D*restoreChordAxisCount g a b c d|≤_
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hLeft hRight)) hJoint).trans_eq (by ring))

end
end JSP960.TrueFourCycle
