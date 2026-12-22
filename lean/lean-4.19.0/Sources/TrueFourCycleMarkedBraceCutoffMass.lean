module

public import TrueFourCycleMarkedBraceCutoff
@[expose] public section

/-! Quantitative support error for the true three-root telescope.
The same iid raw-tape exception works for all pivots and admissible
horizons of the actual active/passive first brace. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

theorem independentPassiveBrace_has_two_paths_at {d : ℕ} {S : Finset Offer}
    (label : Fin d ≃ S) (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (a b c : SeedTag F) (i : Fin d)
    (capacity cutoff : ℕ) (t₁ t₂ t₃ : ℝ) (h₂ : t₂ ≤ 1) (h₃ : t₃ ≤ 1)
    (z : (Fin d → ℝ) × RawTwoTape d)
    (hGood : GoodPhysicalTwoTape z.2 [t₂,t₃]) (hCap : ¬ replicaLongWalk label cutoff z.2)
    (h : independentPassiveBrace i (physicalRootFunction label g a.val t₁)
          (physicalRootFunction label g b.val t₂) (physicalRootFunction label g c.val t₃) z ≠ 0) :
    rootHasPhysicalPairedPivotAt label g hinit hF b i capacity cutoff t₂
      (hybrid z.2 d) (hybrid (pointSwap i z.2) d) ∧
    rootHasPhysicalPairedPivotAt label g hinit hF c i capacity cutoff t₃
      (hybrid z.2 (i.val+1)) (hybrid z.2 i.val) := by
  unfold independentPassiveBrace at h
  obtain ⟨hb,hc⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  exact ⟨leftPhysDiff_has_path_at label g hg hinit hF b i capacity cutoff t₂ h₂ z.2
      [t₂,t₃] hCap hGood (by simp) hb,
    rightPhysDiff_has_path_at label g hg hinit hF c i capacity cutoff t₃ h₃ z.2
      [t₂,t₃] hCap hGood (by simp) hc⟩

theorem activePassiveBrace_short_support_failure_mass {d : ℕ} {S : Finset Offer}
    (label : Fin d ≃ S) (g : Graph) (hg : g.Nodup) (hinit : ∀ T ∈ S.toList, Eligible g T)
    {F : Finset Edge} (hF : F ⊆ g.toFinset) (a b c : SeedTag F)
    (B capacity cutoff : ℕ) (hB : 0 < B) (hl : 0 < cutoff)
    (h : ∀ e : Edge, (incidence S e).card ≤ B)
    (t₁ t₂ t₃ : ℝ) (h₁ : t₁ ≤ 1) (h₂ : t₂ ≤ 1) (h₃ : t₃ ≤ 1) :
    PriorityClockLaw.clockMeasure BookPrivateCavity.clockMeasure {x : RawTwoTape d |
      ∃ i : Fin d, activePassiveBrace i (physicalRootFunction label g a.val t₁)
          (physicalRootFunction label g b.val t₂) (physicalRootFunction label g c.val t₃) x ≠ 0 ∧
        ¬ (rootHasPhysicalPairedPivotAt label g hinit hF a i capacity cutoff t₁
            (hybrid x d) (hybrid (pointSwap i x) d) ∧
          (rootHasPhysicalPairedPivotAt label g hinit hF b i capacity cutoff t₂
                (hybrid x (i.val+1)) (hybrid x i.val) ∨
           rootHasPhysicalPairedPivotAt label g hinit hF c i capacity cutoff t₃
                (hybrid x (i.val+1)) (hybrid x i.val)))} ≤
      ((d * 2 * (6*B)^cutoff : ℕ) : ℝ≥0∞) * (cutoff.factorial : ℝ≥0∞)⁻¹ := by
  let μ := BookPrivateCavity.clockMeasure
  let : NullSingletonClass μ := by unfold μ BookPrivateCavity.clockMeasure; infer_instance
  have H := Filter.eventually_all.mpr (fun i : Fin d =>
    ae_activePassiveBrace_has_two_paths_at label g hg hinit hF a b c i capacity cutoff
      t₁ t₂ t₃ h₁ h₂ h₃)
  refine (measure_mono_ae (t := {x : RawTwoTape d | replicaLongWalk label cutoff x}) ?_).trans ?_
  · filter_upwards [H] with x hx hBad
    obtain ⟨i,hs,hn⟩ := hBad
    by_contra hRaw
    exact hn (hx i hRaw hs)
  · simpa only [Fintype.card_bool,show 2 * (3 * B) = 6 * B by omega] using
      replicaLongWalk_mass (Q:=Bool) label B cutoff hB hl h μ

end
end JSP960.TrueFourCycle

