module

public import SATReverseOptimalTilt
public import SATEnergyCountableBayes
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d n : ℕ} {Γ : SignedReports d} {s : Bool} {f : PortReader d}

abbrev Letter (d : ℕ) := SignedLiteralEdgeReport d
abbrev Screen (d : ℕ) {n : ℕ} (i : Fin n) := OtherSlots i → Output d

def row (Γ : SignedReports d) (s : Bool) (z : Fin n → Bool) (i : Fin n)
    (w : Letter d → ℝ≥0∞) : Measure (Screen d i) :=
  Measure.sum fun r : Fin n → Letter d=>
    (wordRate d s ⟨n,z⟩ r * w (r i)) • tiltedInputs Γ s ⟨⟨n,r⟩,i⟩

theorem row_coeff (hb : PortBayes Γ s f) (z : Fin n → Bool) (i : Fin n)
    (j : Letter d) {T : Set (Screen d i)} (hT : MeasurableSet T) :
    (∫⁻ u in T,(compactPosteriorCoeff j (f n z i u) : ℝ≥0∞) ∂row Γ s z i (fun _=>1)) =
      ∑' r : Fin n → Letter d, wordRate d s ⟨n,z⟩ r *
        (if r i=j then tiltedInputs Γ s ⟨⟨n,r⟩,i⟩ T else 0) := by
  rw [← hb n z i j hT]
  let k := fun u : Screen d i=>(compactPosteriorCoeff j (f n z i u) : ℝ≥0∞)
  change (∫⁻ u in T,k u ∂_) = _
  rw [←withDensity_apply k hT,row,withDensity_sum,Measure.sum_apply _ hT]
  refine tsum_congr fun r=>?_
  rw [withDensity_smul_measure,_root_.smul_apply,smul_eq_mul,mul_one,withDensity_apply k hT]

theorem row_density (hb : PortBayes Γ s f) (hm : ∀ n z i,Measurable (f n z i))
    (z : Fin n → Bool) (i : Fin n) (w : Letter d → ℝ≥0∞) :
    (row Γ s z i (fun _=>1)).withDensity (readWeight w ∘ f n z i) = row Γ s z i w := by
  ext T hT
  rw [withDensity_apply _ hT]
  change (∫⁻ u in T,∑' j,w j * (compactPosteriorCoeff j (f n z i u) : ℝ≥0∞)
    ∂row Γ s z i (fun _=>1)) = _
  have hc (j : Letter d) : Measurable (fun u=>(compactPosteriorCoeff j (f n z i u) : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp ((compactPosteriorCoeff j).continuous.measurable.comp (hm n z i))
  rw [lintegral_tsum (f:=fun j u=>w j * (compactPosteriorCoeff j (f n z i u) : ℝ≥0∞)) (fun j=>(measurable_const.mul (hc j)).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hc _),row_coeff hb z i _ hT,← ENNReal.tsum_mul_left]
  rw [(_root_.tsum_comm (α := ENNReal))]
  conv => rhs; rw [row,Measure.sum_apply _ hT]
  refine tsum_congr fun r=>?_
  rw [tsum_eq_single (r i)]
  · rw [ite_eq_left rfl,_root_.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm]
  · intro j hj
    simp [Ne.symm hj]

theorem row_rate (hb : PortBayes Γ s f) (hm : ∀ n z i,Measurable (f n z i))
    (z : Fin n → Bool) (i : Fin n) {w v : Letter d → ℝ≥0∞} {u : ℝ≥0∞}
    (hu : u ≠ ∞) (hw : ∀ j,w j ≤ u) (hv : ∀ j,v j ≤ w j) :
    rateMeasure (row Γ s z i w) (action w v ∘ f n z i) = row Γ s z i v := by
  rw [← row_density hb hm z i w,← row_density hb hm z i v]
  exact action_rate hu hw hv _ (hm n z i)

#print axioms row_rate
end Response.SATModel.ReverseReport.Cavity
