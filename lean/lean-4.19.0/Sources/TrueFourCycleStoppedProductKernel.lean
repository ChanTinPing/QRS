module

public import TrueFourCycleRefreshUnread
public import RemovalTerminalLawReveal
@[expose] public section

/-! A named stratum of the actual stopped program has an exact
unread product kernel. Scope contains every eager lookup, not just
the successful invocations. This finite-measure version can be used
at zero-mass cells; it never divides by a rare read probability. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {O A : Type*} [Fintype O] [DecidableEq O]

def stoppedScopeCell (P : Program O ℝ A) (r : Finset O) (accept : List O × A → Prop) :
    Set (O → ℝ) :=
  {x | (∀ o ∈ (P.run x).1, o ∈ r) ∧ accept (P.run x)}

def stoppedScopeFill (r : Finset O) :
    ({o : O // o ∈ r} → ℝ) → (O → ℝ) :=
  JSP960.RemovalTerminalLaw.fillUnread (fun o => o ∈ r)

omit [Fintype O] in
theorem measurable_stoppedScopeFill (r : Finset O) : Measurable (stoppedScopeFill r) := by
  apply measurable_pi_lambda
  intro o
  by_cases h : o ∈ r
  · simpa only [stoppedScopeFill,JSP960.RemovalTerminalLaw.fillUnread,dif_pos h]
      using (measurable_pi_apply (⟨o,h⟩ : {o : O // o ∈ r}))
  · simpa only [stoppedScopeFill,JSP960.RemovalTerminalLaw.fillUnread,dif_neg h]
      using (measurable_const : Measurable (fun _ : ({q : O // q ∈ r} → ℝ) => (0:ℝ)))

def stoppedScopeLocal (P : Program O ℝ A) (r : Finset O) (accept : List O × A → Prop) :
    Set ({o : O // o ∈ r} → ℝ) :=
  stoppedScopeFill r ⁻¹' stoppedScopeCell P r accept

omit [Fintype O] in
theorem stopped_scope_cell_iff_fill (P : Program O ℝ A) (r : Finset O)
    (accept : List O × A → Prop) (x : O → ℝ) :
    x ∈ stoppedScopeCell P r accept ↔
      (fun (i : {o : O // o ∈ r}) => x i) ∈ stoppedScopeLocal P r accept := by
  let y := stoppedScopeFill r (fun (i : {o : O // o ∈ r}) => x i)
  have hFill (o : O) (ho : o ∈ r) : y o = x o := by
    simp [y,stoppedScopeFill,JSP960.RemovalTerminalLaw.fillUnread,ho]
  change x ∈ stoppedScopeCell P r accept ↔ y ∈ stoppedScopeCell P r accept
  constructor
  · intro hx
    have hxy : P.run y = P.run x := run_congr_on_reads P x y (fun o ho => hFill o (hx.1 o ho))
    exact ⟨fun o ho => hx.1 o (hxy ▸ ho),by rw [hxy]; exact hx.2⟩
  · intro hy
    have hyx : P.run x = P.run y := run_congr_on_reads P y x
      (fun o ho => (hFill o (hy.1 o ho)).symm)
    exact ⟨fun o ho => hy.1 o (hyx ▸ ho),by rw [hyx]; exact hy.2⟩

theorem measurable_stoppedScopeLocal [Countable A] (P : Program O ℝ A)
    (r : Finset O) (accept : List O × A → Prop)
    (hRun : MeasurableFibers (P.run : (O → ℝ) → List O × A)) :
    MeasurableSet (stoppedScopeLocal P r accept) := by
  apply MeasurableSet.preimage _ (measurable_stoppedScopeFill r)
  exact hRun.event fun out => (∀ o ∈ out.1, o ∈ r) ∧ accept out

theorem stopped_program_product_kernel [Countable A]
    (P : Program O ℝ A) (r : Finset O) (accept : List O × A → Prop)
    (hRun : MeasurableFibers (P.run : (O → ℝ) → List O × A))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let read : O → Prop := fun o => o ∈ r
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O => ℝ) read
    ((PriorityClockLaw.clockMeasure μ).restrict (stoppedScopeCell P r accept)).map split =
      ((Measure.pi (fun _ : {o : O // read o} => μ)).restrict (stoppedScopeLocal P r accept)).prod
        (Measure.pi (fun _ : {o : O // ¬read o} => μ)) := by
  classical
  intro read split
  let B := stoppedScopeLocal P r accept
  have hB : MeasurableSet B := measurable_stoppedScopeLocal P r accept hRun
  have hE : stoppedScopeCell P r accept = split ⁻¹' (B ×ˢ (Set.univ :
      Set ({o : O // ¬read o} → ℝ))) := by
    ext x
    simpa only [split,Set.mem_preimage,MeasurableEquiv.piEquivPiSubtypeProd_apply,
      Set.mem_prod,Set.mem_univ,and_true] using stopped_scope_cell_iff_fill P r accept x
  have hPres := measurePreserving_piEquivPiSubtypeProd (fun _ : O => μ) read
  rw [Measure.restrict_prod_eq_prod_univ, hE]
  ext E hE
  rw [Measure.map_apply split.measurable hE,
    Measure.restrict_apply (hE.preimage split.measurable),←Set.preimage_inter,
    Measure.restrict_apply hE]
  convert hPres.measure_preimage (hE.inter (hB.prod MeasurableSet.univ)).nullMeasurableSet using 3
  all_goals congr 1
  all_goals exact Subsingleton.elim _ _

end
end JSP960.TrueFourCycle

