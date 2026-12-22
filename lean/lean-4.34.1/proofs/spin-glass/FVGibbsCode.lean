module

public import FVGibbsPlus
@[expose] public section

/-!
# Coding infinite-volume laws by finite spin words

A finite cylinder indicator is determined successively by adjoining
one spin. Expectation against all words thus determines a law. By
compactness the word coordinates induce the full weak topology.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

theorem bound_word (s : Config) (w : List ℤ) : |word s w| = 1 := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    change |spin s i * word s w| = 1
    rw [abs_mul, ih]
    unfold spin
    split <;> norm_num

theorem code_bound (p : State) (w : List ℤ) : |code p w| ≤ 1 := by
  unfold code
  refine abs_integral_le_integral_abs.trans ?_
  simp [bound_word]

theorem code_reverse (p : State) (w : List ℤ) :
    code (reverse p) w = (-1:ℝ)^w.length * code p w := by
  have he (s : Config) : word (turn s) w = (-1:ℝ)^w.length * word s w := by
    induction w with
    | nil => simp [word]
    | cons i w ih =>
      have hs : spin (turn s) i = -spin s i := by unfold spin turn; cases s i <;> simp
      change spin (turn s) i * word (turn s) w = (-1:ℝ)^(w.length+1) * (spin s i * word s w)
      rw [hs, ih, pow_succ]
      ring
  rw [code, reverse, ProbabilityMeasure.toMeasure_map,
    integral_map continuous_turn.measurable.aemeasurable (continuous_word w).aestronglyMeasurable]
  simp only [he, integral_const_mul, code]

private def matchOn (F : Finset ℤ) (s : Config) : Set Config :=
  {x | ∀ i ∈ F, x i = s i}

private theorem measurable_match (F : Finset ℤ) (s : Config) : MeasurableSet (matchOn F s) := by
  simp only [matchOn, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private theorem step (p : State) (F : Finset ℤ) (s : Config) (i : ℤ) (w : List ℤ) :
    (∫ x in matchOn (insert i F) s, word x w ∂(p : Measure Config)) =
      ((∫ x in matchOn F s, word x w ∂(p : Measure Config)) +
       spin s i * ∫ x in matchOn F s, word x (i :: w) ∂(p : Measure Config)) / 2 := by
  have he (x : Config) : (matchOn (insert i F) s).indicator (fun y => word y w) x =
      (matchOn F s).indicator (fun y => (word y w + spin s i * word y (i :: w))/2) x := by
    have hw (y : Config) : word y (i :: w) = spin y i * word y w := rfl
    simp only [Set.indicator, matchOn, Set.mem_ofPred_eq, Finset.forall_mem_insert, hw]
    cases h : x i <;> cases k : s i <;> simp [spin,h,k]
  have hi (v : List ℤ) : Integrable (fun x => word x v)
      ((p : Measure Config).restrict (matchOn F s)) :=
    (continuous_word v).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_indicator (measurable_match _ _)]
  simp only [he]
  rw [integral_indicator (measurable_match _ _), integral_div,
    integral_add (hi _) ((hi _).const_mul _), integral_const_mul]

private theorem match_of_code {p q : State} (h : code p = code q) (s : Config) (F : Finset ℤ) :
    (p : Measure Config) (matchOn F s) = (q : Measure Config) (matchOn F s) := by
  have he (w : List ℤ) : (∫ x in matchOn F s, word x w ∂(p : Measure Config)) =
      ∫ x in matchOn F s, word x w ∂(q : Measure Config) := by
    induction F using Finset.induction_on generalizing w with
    | empty =>
      rw [show matchOn ∅ s = Set.univ by ext; simp [matchOn], Measure.restrict_univ,
        Measure.restrict_univ]
      exact congrFun h w
    | @insert i F _ ih => rw [step, step, ih, ih]
  have hv := he []
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [word, measureReal_def] using hv

theorem code_injective : Function.Injective code := by
  intro p q h
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro A hA
  obtain ⟨F,U,hU,rfl⟩ := (mem_measurableCylinders _).mp hA
  let f : Config → F → Bool := F.restrict
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have eq : (p : Measure Config).map f = (q : Measure Config).map f := by
    refine Measure.ext_of_singleton fun y => ?_
    let s := fun i : ℤ => if hi : i ∈ F then y ⟨i,hi⟩ else true
    have he : f ⁻¹' {y} = matchOn F s := by
      ext x
      change f x = y ↔ ∀ i ∈ F, x i = s i
      constructor
      · intro hx i hi
        rw [show s i = y ⟨i,hi⟩ by simp [s, hi]]
        exact congrFun hx ⟨i,hi⟩
      · intro hx
        funext i
        have heq := hx i i.property
        simp only [s, dite_eq_left i.property] at heq
        exact heq
    rw [Measure.map_apply hf (measurableSet_singleton _),
      Measure.map_apply hf (measurableSet_singleton _), he]
    exact match_of_code h s F
  have he := congrArg (fun m : Measure (F → Bool) => m U) eq
  simp only [Measure.map_apply hf hU] at he
  exact he

theorem tendsto_code {X : Type} {u : Filter X} {f : X → State} {p : State}
    (ht : Tendsto f u (𝓝 p)) (w : List ℤ) :
    Tendsto (fun n => code (f n) w) u (𝓝 (code p w)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (.mkOfCompact ⟨_,continuous_word w⟩)

theorem continuous_code : Continuous code :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_pi_nhds.mpr fun _ =>
    tendsto_code tendsto_id _

theorem tendsto_iff_code {X : Type} {u : Filter X} {f : X → State} {p : State} :
    Tendsto f u (𝓝 p) ↔ ∀ w, Tendsto (fun n => code (f n) w) u (𝓝 (code p w)) :=
  (continuous_code.isClosedEmbedding code_injective).isEmbedding.tendsto_nhds_iff.trans
    tendsto_pi_nhds

theorem compactness (f : ℕ → State) :
    ∃ p : State, ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun n => f (u n)) atTop (𝓝 p) := by
  let : FirstCountableTopology State :=
    (continuous_code.isClosedEmbedding code_injective).isEmbedding.firstCountableTopology
  obtain ⟨p,_,u,hu,ht⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ => Set.mem_univ _)
  exact ⟨p,u,hu,ht⟩

end
end FVGibbs
