module


public import BookPrivateCavitySameMStaticObservedCenterL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem staticCommon_color_leading_with_density_L2 {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hTot : ∑ G,P G=1) (kept : StaticParityGraphType V k→Bool)
    (hKeep : ∀ G,kept G=true→StaticGlobalMainGate G)
    (hn : 4≤(Fintype.card V:ℝ)) (N b : ℝ) (hb : 0≤b) :
    staticCommonGatedMoment P kept (fun G=>|staticCommonColorLead G/N-4*b^5|)≤
      Real.sqrt (finiteWeightedMean P (fun G=>(forcedPathCount G.1 1/N-2*b^3)^2)) +
      |2*b^3| * ((2+b)*Real.sqrt (finiteWeightedMean P (fun G=>(scaledObservedDensity G-b)^2))+8/(Fintype.card V:ℝ)) +
      Real.sqrt (finiteWeightedMean P (fun G=>(forcedPathCount G.1 2/N-2*b^5)^2)) := by
  let f₁ (G : StaticParityGraphType V k) := forcedPathCount G.1 1/N-2*b^3
  let fm (G : StaticParityGraphType V k) := physicalColorCenter G.1-b^2
  let f₂ (G : StaticParityGraphType V k) := forcedPathCount G.1 2/N-2*b^5
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>|f₁ G|+|2*b^3| * |fm G|+|f₂ G|) ?_).trans ?_
  · intro G hG
    have he : staticCommonColorLead G/N-4*b^5 =
        (physicalColorCenter G.1 *f₁ G+(2*b^3)*fm G)+f₂ G := by
      unfold f₁ fm f₂ staticCommonColorLead
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
    simp only [abs_mul]
    have hn' : 2≤Fintype.card V := by exact_mod_cast (show (2:ℝ)≤(Fintype.card V:ℝ) by linarith)
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) (physicalColorCenter_le_one_of_global G (hKeep G hG) hn')) _
  simp only [staticCommonGatedMoment_add,staticCommonGatedMoment_mul]
  exact add_le_add (add_le_add (staticCommon_abs_le_true_L2 P hP hTot kept f₁)
    (mul_le_mul_of_nonneg_left (staticCommon_center_true_density_L2 P hP hTot kept hKeep hn b hb) (abs_nonneg _)))
    (staticCommon_abs_le_true_L2 P hP hTot kept f₂)

end JSP960.BookPrivateCavity.SameM

