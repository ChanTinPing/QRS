module

public import TrueFourCycleNativeTerminalConcentration
public import BookSingleSurvivalJointRankLaw
@[expose] public section

/-! Uniformity of the fresh continuous suffix transfers the actual
variance and conditional mean exactly to the discrete genuine
suffix rank; no independence from the old accepted prefix is asserted
beyond the already established mixed prefix/suffix identity. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open MeasureTheory Set Filter
open JSP960.PriorityClockLaw (chamber)
open scoped BigOperators ENNReal Topology
noncomputable section

theorem integral_by_finite_priority_chambers (d : ℕ) (f : (Fin d≃Fin d)→ℝ) (F : (Fin d→ℝ)→ℝ)
    (hF : ∀ e,∀ x∈chamber e,F x=f e) :
    (∫ x,F x ∂(PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure)) = ∑ e,(d.factorial:ℝ)⁻¹*f e := by
  classical
  letI : IsProbabilityMeasure JSP960.BookPrivateCavity.clockMeasure := clockMeasure_isProbability
  letI : NoAtoms JSP960.BookPrivateCavity.clockMeasure := by
    unfold JSP960.BookPrivateCavity.clockMeasure
    infer_instance
  let μ : Measure (Fin d→ℝ) := PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let W (r : Fin d≃Fin d) := (chamber r).indicator (fun _ => f r)
  have hAE : F =ᵐ[μ] fun x => ∑ r,W r x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=Fin d) JSP960.BookPrivateCavity.clockMeasure] with x hx
    have hmem : x∈⋃ r : Fin d≃Fin d,chamber r := by
      rw [PriorityClockLaw.chamber_partition (Equiv.refl (Fin d))]
      exact hx
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hmem
    rw [hF r x hr]
    symm
    rw [Finset.sum_eq_single r]
    · exact Set.indicator_of_mem hr _
    · intro e _ he
      exact Set.indicator_of_not_mem (fun he' => he (PriorityClockLaw.chamber_unique he' hr)) _
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hI (r : Fin d≃Fin d) : Integrable (W r) μ :=
    (integrable_const _).indicator (PriorityClockLaw.measurable_chamber r)
  change (∫ x,F x ∂μ)=_
  rw [integral_congr_ae hAE,integral_finset_sum _ (fun r _ => hI r)]
  apply Finset.sum_congr rfl
  intro e _
  unfold W
  rw [integral_indicator (PriorityClockLaw.measurable_chamber e),integral_const,
    Measure.real,Measure.restrict_apply_univ]
  change (μ (chamber e)).toReal*f e = _
  rw [show μ (chamber e)=(d.factorial:ℝ≥0∞)⁻¹ from
    PriorityClockLaw.uniform_rank JSP960.BookPrivateCavity.clockMeasure e,
    ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem phase_order_on_priority_chamber {d : ℕ} (label : Fin d→Offer)
    (x : Fin d→ℝ) (e : Fin d≃Fin d) (hx : x∈chamber e) :
    c4PhaseOrder label x=List.ofFn (fun i => label (e i)) := by
  have hInj : Function.Injective x := PriorityClockLaw.injective_of_chamber hx
  let R (u v : Fin d) : Prop := x u≤x v
  letI : IsAntisymm (Fin d) R := ⟨fun u v h h' => hInj (le_antisymm h h')⟩
  let f := (List.finRange d).mergeSort (fun i j => decide (x i≤x j))
  let l := List.ofFn (fun i => e i)
  have hPerm : f.Perm l := by
    apply (List.mergeSort_perm _ _).trans
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange d) (List.nodup_ofFn.mpr e.injective)).mpr
    intro i
    exact ⟨fun _ => List.mem_ofFn.mpr ⟨e.symm i,e.apply_symm_apply i⟩,fun _ => List.mem_finRange _⟩
  have hA : f.Pairwise R := by
    simpa [f,R] using (List.sorted_mergeSort (le:=fun i j => decide (x i≤x j))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by simp [le_total]) (List.finRange d))
  have hB : l.Pairwise R :=
    List.pairwise_ofFn.mpr (fun _ _ h => (hx h).le)
  have he := List.eq_of_perm_of_sorted hPerm hA hB
  change f.map label=_
  rw [he,List.map_ofFn]
  rfl

def c4RankIndex {d : ℕ} {I : Type*} (lab : Fin d≃I) :
    (Fin d≃Fin d)≃(Fin d≃I) where
  toFun e := e.trans lab
  invFun e := e.trans lab.symm
  left_inv e := by ext i; simp
  right_inv e := by ext i; simp

theorem integral_priority_with_label {I : Type*} [Fintype I] {d : ℕ}
    (lab : Fin d≃I) (F : (Fin d→ℝ)→ℝ) (f : (Fin d≃I)→ℝ)
    (hF : ∀ e : Fin d≃Fin d,∀ x∈chamber e,F x=f (e.trans lab)) :
    (∫ x,F x ∂(PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure)) =
      mean (rankOutcomeLaw lab) f := by
  classical
  rw [integral_by_finite_priority_chambers d (fun e => f (e.trans lab)) F hF]
  unfold mean rankOutcomeLaw
  exact Equiv.sum_comp (c4RankIndex lab) (fun r : Fin d≃I => (d.factorial:ℝ)⁻¹*f r)

def nativeTerminalC4Score (n : ℕ) (g : Graph) (p : ℝ) : ℝ :=
  signedC4 (centeredAdjacency (terminalEdgeMask (c4PhaseHost n g)) p)

def nativeTerminalC4Mean (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ) : ℝ :=
  let lab := c4SuffixLabel T g
  rootMean JSP960.BookPrivateCavity.clockMeasure
    (c4PhaseScore n _ g (fun j => (lab j).val) p)

set_option maxHeartbeats 900000 in
theorem exact_suffix_c4_functional (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ) (F : ℝ→ℝ) :
    let lab := c4SuffixLabel T g
    let d := Fintype.card (OfferType (suffixCatalog T g))
    (∫ x,F (c4PhaseScore n d g (fun i => (lab i).val) p x) ∂
      (PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure)) =
    mean (suffixLaw T g) (fun r => F (nativeTerminalC4Score n (suffixTerminal T g r) p)) := by
  classical
  intro lab d
  apply integral_priority_with_label lab
  intro e x hx
  change F (c4PhaseScore n d g (fun i => (lab i).val) p x) =
      F (nativeTerminalC4Score n (suffixTerminal T g (e.trans lab)) p)
  unfold c4PhaseScore c4PhaseOutput nativeTerminalC4Score suffixTerminal terminalGraph
  rw [phase_order_on_priority_chamber (fun i => (lab i).val) x e hx]
  rfl

theorem native_terminal_variance_rank_exact (n : ℕ) (T : Finset Offer) (g : Graph) (p : ℝ) :
    nativeTerminalC4Variance n T g p =
      mean (suffixLaw T g) fun r =>
        (nativeTerminalC4Score n (suffixTerminal T g r) p-nativeTerminalC4Mean n T g p)^2 :=
  exact_suffix_c4_functional n T g p (fun z => (z-nativeTerminalC4Mean n T g p)^2)

end
end JSP960.TrueFourCycle

