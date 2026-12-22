module

public import TerminalDegreeLateEnergyActualRisk
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog IntegerCut WitnessMass PairScore SpreadFromGuard
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

def lateDegreeWedgeSeed {n : ℕ} (v y z : Fin n) : Finset Edge :=
  {canonicalEdge v.val y.val,canonicalEdge v.val z.val}

def lateDegreeWedgeLabels {n : ℕ} (v y z : Fin n) : Fin 3→ℕ :=
  ![v.val,y.val,z.val]

theorem late_degree_wedge_edge_ne {n : ℕ} (v y z : Fin n) (h : y≠z) :
    canonicalEdge v.val y.val≠canonicalEdge v.val z.val := by
  intro he
  have hl := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  change min v.val y.val=min v.val z.val at hl
  change max v.val y.val=max v.val z.val at hr
  have hY := min_add_max v.val y.val
  have hZ := min_add_max v.val z.val
  rw [hl,hr] at hY
  exact h (Fin.ext (by omega))

theorem late_degree_wedge_card {n : ℕ} (v y z : Fin n) (h : y≠z) :
    (lateDegreeWedgeSeed v y z).card=2 := by
  unfold lateDegreeWedgeSeed
  rw [card_pair (late_degree_wedge_edge_ne v y z h)]

theorem late_degree_wedge_label_cover {n : ℕ} (v y z : Fin n) (e : Edge)
    (h : e∈lateDegreeWedgeSeed v y z) :
    e.1∈univ.image (lateDegreeWedgeLabels v y z) ∧ e.2∈univ.image (lateDegreeWedgeLabels v y z) := by
  have hv : v.val∈univ.image (lateDegreeWedgeLabels v y z) :=
    mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have hy : y.val∈univ.image (lateDegreeWedgeLabels v y z) :=
    mem_image.mpr ⟨1,mem_univ _,rfl⟩
  have hz : z.val∈univ.image (lateDegreeWedgeLabels v y z) :=
    mem_image.mpr ⟨2,mem_univ _,rfl⟩
  have he (a b : ℕ) (ha : a∈univ.image (lateDegreeWedgeLabels v y z))
      (hb : b∈univ.image (lateDegreeWedgeLabels v y z)) :
      (canonicalEdge a b).1∈univ.image (lateDegreeWedgeLabels v y z) ∧
      (canonicalEdge a b).2∈univ.image (lateDegreeWedgeLabels v y z) := by
    unfold canonicalEdge
    by_cases hab : a≤b
    · simpa [min_eq_left hab,max_eq_right hab] using And.intro ha hb
    · have hba : b≤a := le_of_lt (lt_of_not_ge hab)
      simpa [min_eq_right hba,max_eq_left hba] using And.intro hb ha
  simp only [lateDegreeWedgeSeed,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact he _ _ hv hy
  · exact he _ _ hv hz

def lateDegreeWedgeRisk (q : ℝ) (n : ℕ) (G : Graph) (v y z : Fin n) :=
  if y=z then 0 else lateDegreeActualTemplateRisk q n
    (lateDegreeWedgeSeed v y z) (lateDegreeWedgeLabels v y z) G

def lateDegreeAllWedgeRisk (q : ℝ) (n : ℕ) (G : Graph) :=
  ∑ v : Fin n,∑ y : Fin n,∑ z : Fin n,lateDegreeWedgeRisk q n G v y z

theorem late_degree_actual_wedge_risk_nonneg (q : ℝ) (n : ℕ) (G : Graph) (v y z : Fin n) :
    0≤lateDegreeWedgeRisk q n G v y z := by
  by_cases hh : y=z
  · simp [lateDegreeWedgeRisk,hh]
  · unfold lateDegreeWedgeRisk lateDegreeActualTemplateRisk
    rw [ite_eq_right hh]
    unfold t4Risk
    apply sum_nonneg
    intro r _
    apply sum_nonneg
    intro s _
    have hD : 0≤lowerCommonD n := by
      unfold lowerCommonD actualCodegreeTarget
      positivity
    have hScale := OffPathEnvelope.scale_pos hD
    have hTime : 0≤timeBudget (lowerCommonD n) := by
      unfold timeBudget
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    apply add_nonneg
    · apply add_nonneg
      · unfold pay
        split
        · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (coeff_nonneg (by positivity) _))
        · exact le_rfl
      · split <;> norm_num
    · unfold t4ShortScore
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro b _
      apply sum_nonneg
      intro c _
      apply sum_nonneg
      intro code _
      split
      · unfold clockCoef
        positivity
      · exact le_rfl

theorem late_degree_actual_annealed_wedge_risk {a : ℝ} (ha : 0<a) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      prefixValue (physicalCompleteOffers n) (t4ActualGood n a) (lateDegreeAllWedgeRisk q n)
        (lowerCommonSteps n) 0 (physicalCompleteGraph n) ≤ (n:ℝ)^3*t4CutError a q 2 3 n := by
  filter_upwards [late_degree_actual_single_template_risk ha q hq 2 3,
    eventually_ge_atTop (12:ℕ)] with n hRisk hn
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  let good := t4ActualGood n a
  have hErr : 0≤t4CutError a q 2 3 n := by
    have hη : 0≤sharedCutEta := by norm_num [sharedCutEta]
    have hCorr := integer_cut_polynomial_corridor hη (by norm_num [sharedCutEta]) hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hp : 0≤t4CutP n := (Real.rpow_pos_of_pos hn0 _).le.trans hCorr.1
    have hD : 0≤lowerCommonD n := (Real.rpow_pos_of_pos hn0 _).le.trans hCorr.2.2.1
    have hScale : 0≤OffPathEnvelope.scale (lowerCommonD n) := (OffPathEnvelope.scale_pos hD).le
    unfold t4CutError t4CutS uniformSpreadMultiplier
    positivity
  have hOne (v y z : Fin n) :
      prefixValue T good (fun G=>lateDegreeWedgeRisk q n G v y z) H 0 g≤t4CutError a q 2 3 n := by
    by_cases h : y=z
    · have hC : prefixValue T good (fun G=>lateDegreeWedgeRisk q n G v y z) H 0 g=0 := by
        rw [prefixValue_eq_mixed_expectation]
        unfold PrefixMixture.mean
        simp [lateDegreeWedgeRisk,h]
      rw [hC]
      exact hErr
    · dsimp only [lateDegreeWedgeRisk]
      simp only [ite_eq_right h]
      exact hRisk _ (late_degree_wedge_card v y z h) _
  unfold lateDegreeAllWedgeRisk
  rw [prefix_sum]
  simp_rw [prefix_sum]
  refine (sum_le_sum (fun v _=>sum_le_sum (fun y _=>sum_le_sum (fun z _=>hOne v y z)))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms late_degree_actual_annealed_wedge_risk
end
end JSP960.TerminalDegreeAdaptive
