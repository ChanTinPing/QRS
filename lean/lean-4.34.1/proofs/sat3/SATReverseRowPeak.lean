module

public import SATReverseBayesDecision
public import SATReversePhysicalBayes
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d n : ℕ} {Γ : SignedReports d} {s : Bool} {f : PortReader d}

theorem input_prob (hΓ : BayesProof.Prior Γ) (s : Bool) (z : Fin n → Bool) (i : Fin n)
    (r : Fin n → Letter d) (h : wordRate d s ⟨n,z⟩ r ≠ 0) :
    tiltedInputs Γ s ⟨⟨n,r⟩,i⟩ univ = 1 := by
  rw [BayesProof.tilted_density hΓ s z i r h,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact BayesProof.ratio_mass_general (fun _=>Γ (!s)) (fun t : OtherSlots i=>r t.val)
    (fun t=>BayesProof.live hΓ s ⟨n,z⟩ r h t.val)

theorem row_sum_finite {A B : Type} [inst : MeasurableSpace B]
    {a x : A → ℝ≥0∞} {u : ℝ≥0∞} {μ : A→Measure B} (ha : ∑' i,a i < ∞)
    (hu : u ≠ ∞) (hx : ∀ i,x i ≤ u) (hm : ∀ i,a i ≠ 0 → μ i univ = 1) :
    IsFiniteMeasure (Measure.sum fun i=>(a i*x i) • μ i) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ha (lt_top_iff_ne_top.mpr hu))
  rw [← ENNReal.tsum_mul_right]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun i=>?_
  rw [_root_.smul_apply,smul_eq_mul]
  by_cases h : a i=0
  · simp only [h,zero_mul,le_refl]
  rw [hm i h,mul_one]
  exact mul_le_mul_right (hx i) _
set_option maxHeartbeats 500000 in
theorem row_finite (hΓ : BayesProof.Prior Γ) (s : Bool) (z : Fin n → Bool) (i : Fin n)
    {w : Letter d → ℝ≥0∞} {u : ℝ≥0∞} (hu : u ≠ ∞) (hw : ∀ j,w j ≤ u) :
    IsFiniteMeasure (row Γ s z i w) :=
  row_sum_finite (A:=Fin n → Letter d) (B:=Screen d i) (inst:=MeasurableSpace.pi) (a:=fun r=>wordRate d s ⟨n,z⟩ r) (x:=fun r=>w (r i))
    (μ:=fun r=>tiltedInputs Γ s ⟨⟨n,r⟩,i⟩) (BayesProof.rate_lt_top d s ⟨n,z⟩ i) hu
    (fun r=>hw (r i)) (fun r h=>input_prob hΓ s z i r h)

theorem row_optimal (hΓ : BayesProof.Prior Γ) (hb : PortBayes Γ s f)
    (hm : ∀ n z i,Measurable (f n z i)) (z : Fin n → Bool) (i : Fin n)
    {w v : Letter d → ℝ≥0∞} {u : ℝ≥0∞}
    (hu : u ≠ ∞) (hw : ∀ j,w j ≤ u) (hv : ∀ j,v j ≤ w j) (k : ℕ)
    {a : Screen d i → UnitInterval} (ha : Measurable a) :
    objective k (row Γ s z i w) (row Γ s z i v) a ≤
    objective k (row Γ s z i w) (row Γ s z i v) (action w v ∘ f n z i) := by
  let _ := row_finite hΓ s z i hu hw
  have hx := (action_meas w v).comp (hm n z i)
  rw [← row_rate hb hm z i hu hw hv,objective_self k _ hx]
  exact objective_le k _ hx ha

#print axioms row_optimal
end Response.SATModel.ReverseReport.Cavity
