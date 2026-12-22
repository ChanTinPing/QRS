module

public import TrueFourCycleRawClockEfronStein
public import BookJointSurvivalMeasurable
@[expose] public section

/-! The conditional late-noise reduction for the literal greedy scan.
After the handoff graph is fixed, changing one real triangle clock
changes only a subgraph of this same host. The remaining hypothesis
is the second moment of that physical edit cascade, not of C4. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

local instance c4Sym2Fintype (n : ℕ) : Fintype (Sym2 (Fin n)) :=
  Fintype.ofSurjective (fun p : Fin n × Fin n => Sym2.mk p.1 p.2) (fun q => Sym2.ind (fun a b => ⟨(a,b),rfl⟩) q)

def c4PhaseSite (n : ℕ) (g : Graph) : Sym2 (Fin n) → Bool :=
  Sym2.lift ⟨fun a b => decide (adjacent g a.val b.val),by
    intro a b
    exact Bool.decide_congr (or_comm)⟩

def c4PhaseHost (n : ℕ) (g : Graph) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => c4PhaseSite n g e=true)

theorem c4_phase_host_monotone (n : ℕ) (g k : Graph) (h : ∀ e ∈ g,e∈k) :
    c4PhaseHost n g ⊆ c4PhaseHost n k := by
  intro e he
  induction e using Sym2.ind with
  | mk a b =>
    have hG : adjacent g a.val b.val := by
      have hp := (Finset.mem_filter.mp he).2
      change decide (adjacent g a.val b.val)=true at hp
      exact of_decide_eq_true hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change decide (adjacent k a.val b.val)=true
    exact decide_eq_true (Or.imp (fun h₁ => h _ h₁) (fun h₂ => h _ h₂) hG)

def c4PhaseOrder {d : ℕ} (label : Fin d → Offer) (x : Fin d → ℝ) : List Offer :=
  ((List.finRange d).mergeSort (fun i j => decide (x i ≤ x j))).map label

def c4PhaseOutput (n d : ℕ) (g : Graph) (label : Fin d → Offer) (x : Fin d → ℝ) :
    Finset (Sym2 (Fin n)) :=
  c4PhaseHost n (scan g (c4PhaseOrder label x)).1

theorem c4_phase_output_in_host (n d : ℕ) (g : Graph) (label : Fin d → Offer) (x : Fin d → ℝ) :
    c4PhaseOutput n d g label x ⊆ c4PhaseHost n g :=
  c4_phase_host_monotone _ _ _ (fun _ h => mem_of_mem_scan _ _ h)

theorem c4_phase_output_measurable (n d : ℕ) (g : Graph) (label : Fin d → Offer) :
    MeasurableFibers (c4PhaseOutput n d g label) := by
  let cmp : (Fin d → ℝ) → (Fin d × Fin d → Bool) :=
    fun x ij => decide (x ij.1 ≤ x ij.2)
  have hcmp : MeasurableFibers cmp := by
    intro v
    simp only [cmp,funext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro ij
    cases h : v ij
    · simpa [h] using measurableSet_lt (measurable_pi_apply ij.2) (measurable_pi_apply ij.1)
    · simpa [h] using measurableSet_le (measurable_pi_apply ij.1) (measurable_pi_apply ij.2)
  exact hcmp.comp (fun w => c4PhaseHost n
    (scan g (((List.finRange d).mergeSort (fun i j => w (i,j))).map label)).1)

def c4PhaseEditSize (G K : Finset (Sym2 (Fin n))) : ℝ :=
  ((G\K).card+(K\G).card:ℕ)

def c4PhaseRepivot (n d : ℕ) (g : Graph) (label : Fin d → Offer) (i : Fin d) (x : RawTwoTape d) : ℝ :=
  c4PhaseEditSize (c4PhaseOutput n d g label (hybrid x d))
    (c4PhaseOutput n d g label (hybrid (pointSwap i x) d))

def c4PhaseScore (n d : ℕ) (g : Graph) (label : Fin d → Offer) (p : ℝ) (x : Fin d → ℝ) : ℝ :=
  signedC4 (centeredAdjacency (terminalEdgeMask (c4PhaseOutput n d g label x)) p)

theorem c4_phase_score_measurable (n d : ℕ) (g : Graph) (label : Fin d → Offer) (p : ℝ) :
    Measurable (c4PhaseScore n d g label p) := by
  intro U _
  exact (c4_phase_output_measurable n d g label).event
    (fun F => signedC4 (centeredAdjacency (terminalEdgeMask F) p)∈U)

theorem c4_phase_repivot_measurable (n d : ℕ) (g : Graph) (label : Fin d → Offer) (i : Fin d) :
    Measurable (c4PhaseRepivot n d g label i) := by
  have h := c4_phase_output_measurable n d g label
  have h₁ : MeasurableFibers (fun x : RawTwoTape d => c4PhaseOutput n d g label (hybrid x d)) :=
    fun y => (h y).preimage (hybrid_measurable _)
  have h₂ : MeasurableFibers
      (fun x : RawTwoTape d => c4PhaseOutput n d g label (hybrid (pointSwap i x) d)) :=
    fun y => (h y).preimage ((hybrid_measurable _).comp (pointSwap_measurable i))
  have hP : MeasurableFibers (fun x : RawTwoTape d =>
      (c4PhaseOutput n d g label (hybrid x d), c4PhaseOutput n d g label (hybrid (pointSwap i x) d))) := by
    intro y
    simp only [Prod.ext_iff,Set.ofPred_and]
    exact (h₁ y.1).inter (h₂ y.2)
  intro U _
  exact hP.event (fun q => c4PhaseEditSize q.1 q.2∈U)

theorem actual_suffix_c4_variance_from_cascade
    (n d : ℕ) (g : Graph) (label : Fin d → Offer) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p Δ Q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hΔ : 0 ≤ Δ) (hQ : 0 ≤ Q)
    (hDeg : ∀ a, observedDegree (terminalEdgeMask (c4PhaseHost n g)) a ≤ Δ)
    (hCodeg : ∀ a b, a≠b →
      (∑ c, edgeWeight (terminalEdgeMask (c4PhaseHost n g)) a c*
        edgeWeight (terminalEdgeMask (c4PhaseHost n g)) c b) ≤ Q)
    (cascade : Fin d → ℝ)
    (hCascade : ∀ i, (∫ x,(c4PhaseRepivot n d g label i x)^2 ∂(PriorityClockLaw.clockMeasure μ))
      ≤ cascade i) :
    let R := Δ+(n:ℝ)*p
    let K := Q+2*Δ*p+(n:ℝ)*p^2
    let F := c4PhaseScore n d g label p
    (∫ x,(F x-rootMean μ F)^2 ∂(PriorityClockLaw.clockMeasure μ)) ≤
      (R*(K+4))^2/2 * ∑ i, cascade i := by
  classical
  intro R K F
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  obtain ⟨A,hA⟩ := Finite.bddAbove_range (fun G : Finset (Sym2 (Fin n)) =>
    |signedC4 (centeredAdjacency (terminalEdgeMask G) p)|)
  have hBound (x : Fin d → ℝ) : |F x|≤A := hA ⟨c4PhaseOutput n d g label x,rfl⟩
  have hA0 : 0≤A := (abs_nonneg (F (fun _ => 0))).trans (hBound _)
  have hF : Measurable F := c4_phase_score_measurable n d g label p
  have hES := clockVariance_efronStein μ F hF hA0 hBound
  have hCost (i : Fin d) : (∫ x,(leftDiff i F x)^2 ∂ν)≤(R*(K+4))^2*cascade i := by
    let C := R*(K+4)
    have hm := c4_phase_repivot_measurable n d g label i
    have hc : ∀ x, |c4PhaseRepivot n d g label i x| ≤ 2*(Fintype.card (Sym2 (Fin n)):ℝ) := by
      intro x
      let G := c4PhaseOutput n d g label (hybrid x d)
      let K := c4PhaseOutput n d g label (hybrid (pointSwap i x) d)
      have h1 := (G\K).card_le_univ
      have h2 := (K\G).card_le_univ
      change |(((G\K).card+(K\G).card:ℕ):ℝ)| ≤ _
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hh : (G\K).card+(K\G).card≤2*(Fintype.card (Sym2 (Fin n))) := by omega
      exact_mod_cast hh
    have intSq {f : RawTwoTape d → ℝ} (hM : Measurable f) {b : ℝ}
        (hf : ∀ x,|f x|≤b) : Integrable (fun x => (f x)^2) ν := by
      apply integrate_bounded_real ν (hM.pow_const 2) (b^2)
      intro x
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    have hPoint (x : RawTwoTape d) :
        (leftDiff i F x)^2 ≤ C^2*(c4PhaseRepivot n d g label i x)^2 := by
      have hP := actual_handoff_c4_edit_bound_rows (c4PhaseHost n g) _ _
        (c4_phase_output_in_host n d g label (hybrid x d))
        (c4_phase_output_in_host n d g label (hybrid (pointSwap i x) d))
        hp hp1 hΔ hQ hDeg hCodeg
      simp only [Fintype.card_fin] at hP
      change |leftDiff i F x| ≤ C*c4PhaseRepivot n d g label i x at hP
      have hS := pow_le_pow_left₀ (abs_nonneg _) hP 2
      rwa [sq_abs,mul_pow] at hS
    calc
      _ ≤ ∫ x,C^2*(c4PhaseRepivot n d g label i x)^2 ∂ν :=
        integral_mono (intSq (leftDiff_measurable i hF) (leftDiff_bound hBound i))
          ((intSq hm hc).const_mul _) hPoint
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hCascade i) (sq_nonneg _)
  refine hES.trans ?_
  calc
    _ ≤ (1/2:ℝ)*∑ i, (R*(K+4))^2*cascade i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hCost i)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end
end JSP960.TrueFourCycle

