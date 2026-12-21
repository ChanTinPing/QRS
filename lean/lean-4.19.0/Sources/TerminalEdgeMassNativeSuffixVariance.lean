module

public import TrueFourCycleNativeTerminalConcentration
@[expose] public section

/-! Reuse the same real late-coordinate cascades for the unoriented edge
count. Unlike the four-cycle score, the mass is 1-Lipschitz in the edit size. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem edge_mass_card_edit_bound {α : Type*} [DecidableEq α] (G K : Finset α) :
    |(G.card:ℝ)-(K.card:ℝ)|≤((G\K).card+(K\G).card:ℕ) := by
  have hG₀ := Finset.card_sdiff_add_card_inter G K
  have hK₀ := Finset.card_sdiff_add_card_inter K G
  rw [Finset.inter_comm K G] at hK₀
  have hG : ((G\K).card:ℝ)+((G∩K).card:ℝ)=(G.card:ℝ) := by exact_mod_cast hG₀
  have hK : ((K\G).card:ℝ)+((G∩K).card:ℝ)=(K.card:ℝ) := by exact_mod_cast hK₀
  have h0 : (0:ℝ)≤(G\K).card := Nat.cast_nonneg _
  have h1 : (0:ℝ)≤(K\G).card := Nat.cast_nonneg _
  push_cast
  exact abs_le.mpr ⟨by linarith only [hG,hK,h0],by linarith only [hG,hK,h1]⟩

def phaseEdgeCount (n d : ℕ) (g : Graph) (label : Fin d → Offer) (x : Fin d → ℝ) : ℝ :=
  ((c4PhaseOutput n d g label x).card:ℝ)

theorem phase_edge_count_measurable (n d : ℕ) (g : Graph) (label : Fin d → Offer) :
    Measurable (phaseEdgeCount n d g label) := by
  intro U _
  exact (c4_phase_output_measurable n d g label).event (fun G=>(G.card:ℝ)∈U)

set_option maxHeartbeats 950000 in
theorem actual_suffix_edge_mass_variance_from_cascade
    (n d : ℕ) (g : Graph) (label : Fin d → Offer) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (cascade : Fin d → ℝ)
    (hCascade : ∀ i, (∫ x,(c4PhaseRepivot n d g label i x)^2 ∂(PriorityClockLaw.clockMeasure μ))≤cascade i) :
    let F := phaseEdgeCount n d g label
    (∫ x,(F x-rootMean μ F)^2 ∂(PriorityClockLaw.clockMeasure μ)) ≤ (1/2:ℝ)*∑ i,cascade i := by
  intro F
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure μ
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  obtain ⟨A,hA⟩ := Finite.bddAbove_range (fun G : Finset (Sym2 (Fin n)) => |(G.card:ℝ)|)
  have hBound (x : Fin d → ℝ) : |F x|≤A := hA ⟨c4PhaseOutput n d g label x,rfl⟩
  have hA0 : 0≤A := (abs_nonneg (F (fun _ => 0))).trans (hBound _)
  have hF : Measurable F := phase_edge_count_measurable n d g label
  refine (clockVariance_efronStein μ F hF hA0 hBound).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  have hPoint (x : RawTwoTape d) : |leftDiff i F x| ≤ c4PhaseRepivot n d g label i x :=
    edge_mass_card_edit_bound (c4PhaseOutput n d g label (hybrid x d))
      (c4PhaseOutput n d g label (hybrid (pointSwap i x) d))
  have hc (x : RawTwoTape d) : |c4PhaseRepivot n d g label i x| ≤ 2*A := by
    let G := c4PhaseOutput n d g label (hybrid x d)
    let K := c4PhaseOutput n d g label (hybrid (pointSwap i x) d)
    have hG := Finset.card_le_card (Finset.sdiff_subset : G\K⊆G)
    have hK := Finset.card_le_card (Finset.sdiff_subset : K\G⊆K)
    have HG := hBound (hybrid x d)
    have HK := hBound (hybrid (pointSwap i x) d)
    change |(G.card:ℝ)|≤A at HG
    change |(K.card:ℝ)|≤A at HK
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at HG HK
    change |(((G\K).card+(K\G).card:ℕ):ℝ)|≤_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    have hG' : ((G\K).card:ℝ)≤G.card := by exact_mod_cast hG
    have hK' : ((K\G).card:ℝ)≤K.card := by exact_mod_cast hK
    linarith only [hG',hK',HG,HK]
  have intSq {f : RawTwoTape d → ℝ} (hM : Measurable f) {b : ℝ}
      (hf : ∀ x,|f x|≤b) : Integrable (fun x => (f x)^2) ν := by
    apply integrate_bounded_real ν (hM.pow_const 2) (b^2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  refine (integral_mono (intSq (leftDiff_measurable i hF) (leftDiff_bound hBound i))
    (intSq (c4_phase_repivot_measurable n d g label i) hc) (fun x=>?_)).trans (hCascade i)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hPoint x) 2

def nativeTerminalEdgeVariance (n : ℕ) (T : Finset Offer) (g : Graph) : ℝ :=
  let os := suffixCatalog T g
  let lab := c4SuffixLabel T g
  let d := Fintype.card (OfferType os)
  let f := phaseEdgeCount n d g (fun j => (lab j).val)
  ∫ x,(f x-rootMean clockMeasure f)^2 ∂(PriorityClockLaw.clockMeasure clockMeasure)

theorem native_terminal_edge_variance_le_repivot (n : ℕ) (T : Finset Offer) (g : Graph) :
    nativeTerminalEdgeVariance n T g≤(1/2:ℝ)*nativeTerminalRepivotSum n T g := by
  let os := suffixCatalog T g
  let lab := c4SuffixLabel T g
  let d := Fintype.card (OfferType os)
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure clockMeasure
  let cost (i : Fin d) := ∫ x,(c4PhaseRepivot n d g (fun j => (lab j).val) i x)^2 ∂ν
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  exact actual_suffix_edge_mass_variance_from_cascade n d g _ clockMeasure cost (fun _=>le_rfl)

#print axioms native_terminal_edge_variance_le_repivot

end
end JSP960.TrueFourCycle
