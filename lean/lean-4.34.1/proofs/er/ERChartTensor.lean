module

public import ERChartStationary
@[expose] public section

/-! Lift the scalar calibration identity to all ordered words.
After one coordinate has been integrated, the remaining test is
again a continuous function of the remaining scalar list. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

abbrev iid {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => μ.toMeasure)

theorem cons_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X → Y} {b : X → Fin n → Y} (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun x => Fin.cons (a x) (b x) : X → Fin (n+1) → Y) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using ca
  | succ j => simpa [Function.comp_def] using (continuous_apply j).comp cb

theorem peel {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    (s : X → UnitInterval) (cs : Continuous s)
    (g : (Fin (n+1) → UnitInterval) → ℝ) (cg : Continuous g)
    (w : Fin (n+1) → X → ℝ) (cw : ∀ i, Continuous (w i)) :
    (∫ y, g (s ∘ y) * ∏ i, w i (y i) ∂iid μ (n+1)) =
      ∫ y, (∫ x, g (Fin.cons (s x) (s ∘ y)) * w 0 x ∂μ.toMeasure) *
        (∏ i : Fin n, w i.succ (y i)) ∂iid μ n := by
  let F (z : X × (Fin n → X)) :=
    g (Fin.cons (s z.1) (s ∘ z.2)) * w 0 z.1 * ∏ i : Fin n, w i.succ (z.2 i)
  have cont : Continuous F := by
    have h : Continuous (fun z : X × (Fin n → X) => s ∘ z.2) :=
      continuous_pi fun i => cs.comp ((continuous_apply i).comp continuous_snd)
    exact ((cg.comp (cons_cont (cs.comp continuous_fst) h)).mul
      ((cw 0).comp continuous_fst)).mul (continuous_finsetProd _ fun i _ =>
        (cw i.succ).comp ((continuous_apply i).comp continuous_snd))
  have int : Integrable F (μ.toMeasure.prod (iid μ n)) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.trans ?_ ((integral_prod_symm F int).trans ?_)
  · rw [← ((measurePreserving_piFinSuccAbove
      (α:=fun _ : Fin (n+1) => X) (fun _ => μ.toMeasure) 0).symm).integral_comp']
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    have e : s ∘ (Fin.cons z.1 z.2 : Fin (n+1) → X) =
        (Fin.cons (s z.1) (s ∘ z.2) : Fin (n+1) → UnitInterval) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_zero',e,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,F,mul_assoc]
  simp only [F,integral_mul_const]

theorem tensor_transfer {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (P : ER.Law)
    (s : X → UnitInterval) (cs : Continuous s)
    (g : (Fin n → UnitInterval) → ℝ) (cg : Continuous g)
    (w : Fin n → X → ℝ) (v : Fin n → UnitInterval → ℝ)
    (cw : ∀ i, Continuous (w i)) (cv : ∀ i, Continuous (v i))
    (eq : ∀ i, ∀ f : C(UnitInterval,ℝ), (∫ x, f (s x) * w i x ∂μ.toMeasure) =
      ∫ u, f u * v i u ∂P.toMeasure) :
    (∫ y, g (s ∘ y) * ∏ i, w i (y i) ∂iid μ n) =
      ∫ y, g y * ∏ i, v i (y i) ∂iid P n := by
  induction n with
  | zero =>
    have e (x : Fin 0 → UnitInterval) : g x = g Fin.elim0 :=
      congrArg g (Subsingleton.elim _ _)
    simp [e]
  | succ n ih =>
    rw [peel μ s cs g cg w cw]
    refine Eq.trans ?_ (peel P id continuous_id g cg v cv).symm
    let f (u : Fin n → UnitInterval) : C(UnitInterval,ℝ) :=
      ⟨fun x => g (Fin.cons x u),cg.comp (cons_cont continuous_id continuous_const)⟩
    let G (u : Fin n → UnitInterval) := ∫ t, f u t * v 0 t ∂P.toMeasure
    have c : Continuous (fun z : (Fin n → UnitInterval) × UnitInterval => f z.1 z.2 * v 0 z.2) :=
      (cg.comp (cons_cont continuous_snd continuous_fst)).mul ((cv 0).comp continuous_snd)
    have cg' : Continuous G := by
      unfold G
      simpa using continuous_parametric_integral_of_continuous
        (μ:=P.toMeasure) (f:=fun u t => f u t * v 0 t) c isCompact_univ
    refine Eq.trans ?_ (ih G cg' (fun i => w i.succ) (fun i => v i.succ)
      (fun i => cw i.succ) (fun i => cv i.succ) (fun i => eq i.succ))
    exact integral_congr_ae (Eventually.of_forall fun y => congrArg
      (· * ∏ i : Fin n, w i.succ (y i)) (eq 0 (f (s ∘ y))))

#print axioms tensor_transfer
end Response.ERLower.Chart
