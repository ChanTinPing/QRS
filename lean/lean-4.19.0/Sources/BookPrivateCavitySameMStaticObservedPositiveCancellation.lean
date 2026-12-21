module


public import BookPrivateCavitySameMStaticObservedKeepLoss
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem staticCommon_positiveCentered_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hMass : ∑ G,P G=1)
    (kept : StaticParityGraphType V k→Bool) (L : ℕ) (hL : 0<L)
    (n b : ℝ) (hCenter : ∀ G,kept G=true→|physicalColorCenter G.1|≤1) :
    staticCommonGatedMoment P kept
      (fun G=>|(physicalFreshChordCount G.1 L-physicalColorCenter G.1*forcedPathCount G.1 L)/n|) ≤
      2*Real.sqrt (finiteWeightedMean P
        (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 L):ℝ)/n-b^(2*L+3))^2)) +
      2*Real.sqrt (finiteWeightedMean P
        (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 L):ℝ)/n-b^(2*L+1))^2)) +
      |2*b^(2*L+1)| * staticCommonGatedMoment P kept (fun G=>|physicalColorCenter G.1-b^2|) := by
  let F (G : StaticParityGraphType V k) := (Fintype.card (staticLabelledAlternatingFreshChord G.1 L):ℝ)/n-b^(2*L+3)
  let H (G : StaticParityGraphType V k) := (Fintype.card (staticLabelledAlternatingPath G.1 L):ℝ)/n-b^(2*L+1)
  let E (G : StaticParityGraphType V k) := physicalColorCenter G.1-b^2
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>2*|F G| + 2*|H G| + |2*b^(2*L+1)| * |E G|) ?_).trans ?_
  · intro G hg
    have he :
        (physicalFreshChordCount G.1 L-physicalColorCenter G.1*forcedPathCount G.1 L)/n=
          (2*F G-2*(physicalColorCenter G.1*H G))-(2*b^(2*L+1))*E G := by
      unfold F H E
      rw [physicalFreshChordCount_eq_labelled hL _ G.2.2.2.1,forcedPathCount_eq_labelledAlternatingPath hL _ G.2.2.2.1,
        show 2*L+3=2+(2*L+1) by omega,pow_add]
      ring
    rw [he]
    have ha (x y : ℝ) : |x-y|≤|x|+|y| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
    refine (ha _ _).trans (add_le_add ?_ ?_)
    · refine (ha _ _).trans ?_
      simp only [abs_mul,show |(2:ℝ)|=2 by norm_num]
      have h := mul_le_of_le_one_left (abs_nonneg (H G)) (hCenter G hg)
      linarith
    · rw [abs_mul]
  · simp only [staticCommonGatedMoment_add,staticCommonGatedMoment_mul]
    exact add_le_add_right (add_le_add
      (mul_le_mul_of_nonneg_left (staticCommon_abs_le_true_L2 P hP hMass kept F) (by norm_num))
      (mul_le_mul_of_nonneg_left (staticCommon_abs_le_true_L2 P hP hMass kept H) (by norm_num))) _

noncomputable def finitePositiveCancellationBound {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (kept : StaticParityGraphType V k→Bool) (L : ℕ) (n b : ℝ) : ℝ :=
  2*Real.sqrt (finiteWeightedMean P
    (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 L):ℝ)/n-b^(2*L+3))^2)) +
  2*Real.sqrt (finiteWeightedMean P
    (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 L):ℝ)/n-b^(2*L+1))^2)) +
  |2*b^(2*L+1)| * staticCommonGatedMoment P kept (fun G=>|physicalColorCenter G.1-b^2|)

theorem staticCommon_longFiniteCentered_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hMass : ∑ G,P G=1)
    (kept : StaticParityGraphType V k→Bool) (r : ℕ) (n b : ℝ) (hn : 0<n)
    (hCenter : ∀ G,kept G=true→|physicalColorCenter G.1|≤1) :
    staticCommonGatedMoment P kept
      (fun G=>|longFinitePathCentered G.1 (physicalColorCenter G.1) r/n|) ≤
      (∑ L ∈ Finset.Icc 3 r, finitePositiveCancellationBound P kept L n b)+
      ∑ L∈Finset.Icc 3 r,staticCommonGatedMoment P kept (fun G=>physicalStaleChordCount G.1 L)/n := by
  classical
  let m (G : StaticParityGraphType V k) := physicalColorCenter G.1
  let F (G : StaticParityGraphType V k) (L : ℕ) := (physicalFreshChordCount G.1 L-m G*forcedPathCount G.1 L)/n
  let S (G : StaticParityGraphType V k) (L : ℕ) := physicalStaleChordCount G.1 L/n
  let R := Finset.Icc 3 r
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>(∑ L∈R,|F G L|)+∑ L∈R,S G L) ?_).trans ?_
  · intro G _
    rw [longFinitePathCentered_exact _ _ _ G.2.2.2.1,Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    change _≤(∑ L∈R,|F G L|)+∑ L∈R,S G L
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro L _
    rw [show (-1:ℝ)^L*(physicalFreshChordCount G.1 L+physicalStaleChordCount G.1 L-
      m G*forcedPathCount G.1 L)/n=(-1:ℝ)^L*(F G L+S G L) by unfold F S; ring]
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine (abs_add_le _ _).trans ?_
    have hs : 0≤S G L := by unfold S physicalStaleChordCount; positivity
    rw [abs_of_nonneg hs]
  · rw [staticCommonGatedMoment_add]
    simp only [staticCommonGatedMoment_sum]
    apply add_le_add
    · exact Finset.sum_le_sum (fun L hL=>staticCommon_positiveCentered_budget P hP hMass kept L
        (by have := (Finset.mem_Icc.mp hL).1; omega) n b hCenter)
    · simp only [S,div_eq_inv_mul,staticCommonGatedMoment_mul]
      exact le_rfl

end JSP960.BookPrivateCavity.SameM

