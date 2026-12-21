module

public import ERWarningSocket
@[expose] public section

/-! The two bare half-edges at a sampled socket have iid histories.
Blank-letter bounds hold also for histories with zero mass. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k l : ℕ} {d : ℝ} {J : Type} (hk : 2 ≤ k)

theorem mass_swap (P Q : ER.Law) (x y : Option (Fin k)) :
    (∫ s, shoulder hk Q x y s ∂P.toMeasure) = ∫ t, shoulder hk P y x t ∂Q.toMeasure := by
  let f := fun z : UnitInterval × UnitInterval => omega hk z.1 z.2 x y
  have int : Integrable f (P.toMeasure.prod Q.toMeasure) :=
    (omega_cont hk x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.trans (integral_prod f int).symm ((integral_prod_symm f int).trans ?_)
  unfold shoulder
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => integral_congr_ae
    (Filter.Eventually.of_forall fun s => omega_rev hk s t x y)

theorem shoulder_bounds (P : ER.Law) (s : UnitInterval) :
    s.val * wild P ≤ shoulder hk P none none s ∧
      shoulder hk P none none s ≤ 2 * (s.val * wild P) := by
  let f := fun t : UnitInterval => omega hk s t none none
  let g := fun t : UnitInterval => s.val * t.val
  have step (g : UnitInterval × UnitInterval → ℝ) (cg : Continuous g) :
      Continuous (fun t => g (s,t)) := cg.comp (continuous_const.prodMk continuous_id)
  have cf : Continuous f := step _ (omega_cont hk none none)
  have ig : Integrable g P.toMeasure :=
    (show Continuous g by unfold g; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ii : Integrable f P.toMeasure :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (t) : g t ≤ f t ∧ f t ≤ 2*g t := by
    simpa [f,g,portMass,blanks] using portMass_blanks hk s t () () () ()
  have bound := And.intro (integral_mono ig ii fun t => (h t).1)
    (integral_mono ii (ig.const_mul 2) fun t => (h t).2)
  simpa only [integral_const_mul,shoulder,f,g,wild] using bound

theorem scalar_bounds (P : ER.Law) : 0 ≤ wild P ∧ wild P ≤ 1 := by
  have int : Integrable (fun s : UnitInterval => s.val) P.toMeasure :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨integral_nonneg (fun s => s.property.1),by
    simpa [wild] using integral_mono int (integrable_const 1) fun s => s.property.2⟩

theorem both_bounds (P Q : ER.Law) :
    wild P * wild Q ≤ ∫ s, shoulder hk Q none none s ∂P.toMeasure ∧
      (∫ s, shoulder hk Q none none s ∂P.toMeasure) ≤ 2 * (wild P * wild Q) := by
  have int : Integrable (fun s : UnitInterval => s.val * wild Q) P.toMeasure :=
    (show Continuous (fun s : UnitInterval => s.val * wild Q) by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ii : Integrable (shoulder hk Q none none) P.toMeasure :=
    (shoulder_cont hk _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := And.intro (integral_mono int ii fun s => (shoulder_bounds hk Q s).1)
    (integral_mono ii (int.const_mul 2) fun s => (shoulder_bounds hk Q s).2)
  simpa only [integral_const_mul,integral_mul_const,wild] using h

variable [Fintype J] (ν : Probe.Law J) (U : J → ER.Law) (hd : 0 < d) (B : Builder J l)

def μ (i : J) := ν.w i * wild (U i)
def left (a : Tag J k) := μ ν U a.1.1

theorem μ_nn (i : J) : 0 ≤ μ ν U i := mul_nonneg (ν.nonneg _) (scalar_bounds _).1

theorem symmetric (hs : Stationary hk ν U hd B) (a : Tag J k) :
    Macro.supply hd (stars hk ν U B) a.swap = Macro.supply hd (stars hk ν U B) a := by
  rw [supply_eq hk ν U hd B hs,supply_eq hk ν U hd B hs]
  simp only [edgeMass,Prod.swap]
  rw [mass_swap hk (U a.2.1) (U a.1.1),mul_left_comm]

theorem marginals (hs : Stationary hk ν U hd B) :
    Macro.Marginals hd (stars hk ν U B) Prod.swap send side (μ ν U) (left ν U)
      (∑ i, μ ν U i) where
  nn := μ_nn ν U
  ln _ := μ_nn ν U _
  range := ⟨sum_nonneg fun i _ => μ_nn ν U i,
    (sum_le_sum fun i _ => mul_le_of_le_one_right (ν.nonneg i) (scalar_bounds (U i)).2).trans_eq ν.total⟩
  bound a ha := by
    rw [supply_eq hk ν U hd B hs]
    obtain ⟨h1,h2⟩ := both_bounds hk (U a.1.1) (U a.2.1)
    simp only [Macro.emptyPort,send,Prod.swap] at ha
    simp only [edgeMass,left,side,μ,ha.1,ha.2]
    have nn := mul_nonneg (ν.nonneg a.1.1) (ν.nonneg a.2.1)
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 nn,mul_le_mul_of_nonneg_left h2 nn]
  sum j := by
    simp [Fintype.sum_prod_type,Fintype.sum_option,Macro.emptyPort,send,side,left]

#print axioms marginals
#print axioms symmetric
end Response.ERLower.WordKernel
