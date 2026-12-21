module

public import FVGibbsCode
@[expose] public section

/-!
# Reversal of the entire cluster set

Every finite list of word moments and every open simultaneous test has
the same recurrence event after spin reversal, modulo a null set. A
countable family of such tests determines all subsequential limits.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

abbrev Words := Finset (List ℤ)

theorem measurable_frequent {f : ℕ → Set Ω} (hf : ∀ n, MeasurableSet (f n)) :
    MeasurableSet {ω | ∃ᶠ n in atTop, ω ∈ f n} := by
  have he : {ω | ∃ᶠ n in atTop, ω ∈ f n} = ⋂ m : ℕ, ⋃ n ≥ m, f n := by
    ext ω
    simp [frequently_atTop]
  rw [he]
  exact MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hf n

private def visits (β σ : ℝ) (j : Selection) (F : Words) (A : Set (F → ℝ))
    (f : State → State) : Set Ω :=
  {ω | ∃ᶠ n in atTop, F.restrict (code (f (plus β σ j n ω))) ∈ A}

private theorem returns (β : ℝ) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hs : FVChaos.Symmetric ν) (hj : Middle j) (F : Words) {A : Set (F → ℝ)}
    (ha : MeasurableSet A) :
    ∀ᵐ ω ∂μ ν, ω ∈ visits β σ j F A reverse → ω ∈ visits β σ j F A id := by
  let B := visits β σ j F A id
  let C := visits β σ j F A reverse
  have hb : MeasurableSet B := by
    refine measurable_frequent (f := fun n => {ω | F.restrict (code (plus β σ j n ω)) ∈ A})
      (fun n => ha.preimage (Measurable.of_eval fun w => ?_))
    change Measurable (fun ω => code (plus β σ j n ω) w.val)
    simp only [code_plus]
    exact FVChaos.measurable_mean _ _ _ _ _
  have hc : MeasurableSet C := by
    refine measurable_frequent
      (f := fun n => {ω | F.restrict (code (reverse (plus β σ j n ω))) ∈ A})
      (fun n => ha.preimage (Measurable.of_eval fun w => ?_))
    change Measurable (fun ω => code (reverse (plus β σ j n ω)) w.val)
    simp only [code_reverse, code_plus]
    exact measurable_const.mul (FVChaos.measurable_mean _ _ _ _ _)
  have he : (μ ν).restrict B = (μ ν).restrict C := by
    apply CylinderSymmetry.restrict_eq hb
    intro S
    let U := F.biUnion List.toFinset ∪ (S.image Prod.fst ∪ S.image Prod.snd)
    refine ⟨Gauge.flip U, FVChaos.preserving hs U, ?_, ?_⟩
    · intro ω e h
      have h₁ : e.1 ∈ U :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h))
      have h₂ : e.2 ∈ U :=
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h))
      simp [Gauge.flip, Gauge.sign, h₁, h₂]
    · filter_upwards [FVChaos.words_flip β hσ hm hv hj U] with ω hω
      apply frequently_congr
      filter_upwards [hω] with n hn
      have h : F.restrict (code (plus β σ j n (Gauge.flip U ω))) =
          F.restrict (code (reverse (plus β σ j n ω))) := by
        funext w
        change code _ w.val = code _ w.val
        rw [code_reverse, code_plus, code_plus]
        exact hn w.val fun i hi => Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨w.val,w.property,List.mem_toFinset.mpr hi⟩)
      exact iff_of_eq (congrArg (· ∈ A) h)
  have htest := congrArg (fun m : Measure Ω => m (C ∩ Bᶜ)) he
  have h₀ : C ∩ Bᶜ ∩ B = ∅ := by ext; simp
  have h₁ : C ∩ Bᶜ ∩ C = C ∩ Bᶜ := Set.inter_eq_left.mpr Set.inter_subset_left
  rw [Measure.restrict_apply (hc.inter hb.compl), Measure.restrict_apply (hc.inter hb.compl),
    h₀, h₁, measure_empty] at htest
  rw [ae_iff]
  simp only [not_imp]
  exact htest.symm

/-- The same probability-one set works for all actual cluster points. -/
theorem reversal (β : ℝ) (hσ : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hs : FVChaos.Symmetric ν) (hj : Middle j) :
    ∀ᵐ ω ∂μ ν, ∀ p : State, IsLimit β σ j ω p → IsLimit β σ j ω (reverse p) := by
  have ht : ∀ᵐ ω ∂μ ν, ∀ (F : Words) (A : Set (F → ℝ)), A ∈ countableBasis (F → ℝ) →
      ω ∈ visits β σ j F A reverse → ω ∈ visits β σ j F A id :=
    ae_all_iff.mpr fun F => (ae_ball_iff (countable_countableBasis _)).mpr fun _ ha =>
      returns β hσ hm hv hs hj F ((isBasis_countableBasis _).isOpen ha).measurableSet
  filter_upwards [ht] with ω hω
  rintro p ⟨u,hu,hp⟩
  have hcluster : MapClusterPt (code (reverse p)) atTop
      (fun n => code (plus β σ j n ω)) := by
    refine mapClusterPt_iff_frequently.mpr fun V hV => ?_
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨F,t,h₁,h₂⟩ := hV
    have hc : Set.univ.pi (fun w : F => t w.val) ∈ 𝓝 (F.restrict (code (reverse p))) :=
      set_pi_mem_nhds Set.finite_univ (fun _ _ => h₁ _)
    obtain ⟨A,ha,ha',ha''⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp hc
    have hconv : Tendsto (fun n => F.restrict (code (reverse (plus β σ j (u n) ω))))
        atTop (𝓝 (F.restrict (code (reverse p)))) := by
      apply tendsto_pi_nhds.mpr
      intro w
      change Tendsto (fun n => code (reverse (plus β σ j (u n) ω)) w.val) _
        (𝓝 (code (reverse p) w.val))
      simp only [code_reverse]
      exact (tendsto_code hp w.val).const_mul _
    have hf : ω ∈ visits β σ j F A reverse := by
      refine frequently_atTop.mpr fun N => ?_
      obtain ⟨n,hn,hn'⟩ := ((hu.tendsto_atTop.eventually (eventually_ge_atTop N)).and
        (hconv.eventually (((isBasis_countableBasis _).isOpen ha).mem_nhds ha'))).exists
      exact ⟨u n,hn,hn'⟩
    exact (hω F A ha hf).mono fun n hn => h₂ fun i hi =>
      ha'' hn (⟨i,hi⟩ : F) (Set.mem_univ _)
  obtain ⟨v,hv',ht'⟩ := hcluster.tendsto_subseq
  exact ⟨v,hv',tendsto_iff_code.mpr (tendsto_pi_nhds.mp ht')⟩

end
end FVGibbs
