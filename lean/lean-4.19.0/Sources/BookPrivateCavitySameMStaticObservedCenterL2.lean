module


public import BookPrivateCavitySameMStaticObservedPositiveCancellation
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def scaledObservedDensity {k : ℕ} (G : StaticParityGraphType V k) : ℝ :=
  Real.sqrt (Fintype.card V) * observedDensity G.1

theorem physicalColorCenter_compare_density {k : ℕ} (G : StaticParityGraphType V k) (b : ℝ) (hb : 0≤b)
    (hn : 4≤(Fintype.card V:ℝ)) (hG : StaticGlobalMainGate G) :
    |physicalColorCenter G.1-b^2| ≤
      (2+b)*|scaledObservedDensity G-b|+8/(Fintype.card V:ℝ) := by
  classical
  let n := (Fintype.card V:ℝ)
  let x := scaledObservedDensity G
  have hn0 : 0<n := by linarith
  have hCenter : physicalColorCenter G.1=(1-2/n)*x^2 := by
    unfold physicalColorCenter x scaledObservedDensity
    simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat,mul_pow]
    have hnV : 0≤(Fintype.card V:ℝ) := by positivity
    rw [Real.sq_sqrt hnV]
    change (n+2-4)*observedDensity G.1^2=(1-2/n)*(n*observedDensity G.1^2)
    field_simp
    ring
  have hX : 0≤x := by
    unfold x scaledObservedDensity observedDensity observedDegree
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply div_nonneg
    · exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>by split <;> norm_num))
    · simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
      apply mul_nonneg <;> linarith [show 0≤(Fintype.card V:ℝ) by positivity]
  have hD : 0≤physicalColorCenter G.1 := by
    rw [hCenter]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))) (sq_nonneg _)
  have hOne : physicalColorCenter G.1≤1 := by
    have hN : 2≤Fintype.card V := by exact_mod_cast (show (2:ℝ)≤(Fintype.card V:ℝ) by linarith)
    simpa only [abs_of_nonneg hD] using physicalColorCenter_le_one_of_global G hG hN
  rw [hCenter] at hOne
  have hScale : 1/2≤1-2/n := by
    have hh : 2/n≤1/2 := (div_le_iff₀ hn0).mpr (by linarith)
    linarith
  have hXsq : x^2≤4 := by
    have h := (mul_le_mul_of_nonneg_right hScale (sq_nonneg x)).trans hOne
    linarith
  have hX2 : x≤2 := by nlinarith
  calc
    _ ≤ |x^2-b^2|+|(2/n)*x^2| := by
      rw [hCenter,show (1-2/n)*x^2-b^2=(x^2-b^2)+(-((2/n)*x^2)) by ring]
      simpa only [abs_neg] using abs_add_le (x^2-b^2) (-((2/n)*x^2))
    _ ≤ (2+b)*|x-b|+8/n := by
      rw [show x^2-b^2=(x+b)*(x-b) by ring,abs_mul,abs_of_nonneg (add_nonneg hX hb),
        abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg x))]
      refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) ?_
      calc
        _ ≤ (2/n)*4 := mul_le_mul_of_nonneg_left hXsq (by positivity)
        _ = _ := by ring

theorem staticCommon_center_true_density_L2 {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hMass : ∑ G,P G=1)
    (kept : StaticParityGraphType V k→Bool) (hKeep : ∀ G,kept G=true→StaticGlobalMainGate G)
    (hn : 4≤(Fintype.card V:ℝ)) (b : ℝ) (hb : 0≤b) :
    staticCommonGatedMoment P kept (fun G=>|physicalColorCenter G.1-b^2|) ≤
      (2+b)*Real.sqrt (finiteWeightedMean P (fun G=>(scaledObservedDensity G-b)^2))+8/(Fintype.card V:ℝ) := by
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>(2+b)*|scaledObservedDensity G-b|+8/(Fintype.card V:ℝ))
    (fun G hG=>physicalColorCenter_compare_density G b hb hn (hKeep G hG))).trans ?_
  rw [staticCommonGatedMoment_add,staticCommonGatedMoment_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (staticCommon_abs_le_true_L2 P hP hMass kept
    (fun G=>scaledObservedDensity G-b)) (by positivity)) ?_
  have h0 : (0:ℝ)≤8/(Fintype.card V:ℝ) := by positivity
  unfold staticCommonGatedMoment
  refine (Finset.sum_le_sum (fun G _=>?_)).trans (show ∑ G,P G*(8/(Fintype.card V:ℝ))≤_ by
    rw [←Finset.sum_mul,hMass,one_mul])
  by_cases hG : kept G=true
  · rw [ite_eq_left hG]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) h0
  · rw [ite_eq_right hG]
    exact mul_nonneg (hP G) h0

end JSP960.BookPrivateCavity.SameM

