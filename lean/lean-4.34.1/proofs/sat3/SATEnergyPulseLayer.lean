module

public import SATEnergyVariablePulses
public import SATReverseStarMasks
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


theorem arm_pos (m : ℕ) : 0 < armCost m := by
  apply ENNReal.ofReal_pos.mpr
  unfold poissonMass
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos (lt_max_of_lt_left Boundary.rate_pos) _)) (by positivity)

theorem on_layer {P : WholeHalf → Prop} (h : ∀ᵐ p ∂wholeBareLaw,P p) (m n : ℕ) :
    ∀ᵐ x ∂pairLaw m n,P (gatherStar (pairStar x)) := by
  have hz : ∀ᵐ p ∂wholeStarLaw,P (gatherStar p) :=
    (show MeasurePreserving gatherStar wholeStarLaw wholeBareLaw from
      ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩).quasiMeasurePreserving.ae h
  obtain ⟨S,hS,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hz)
  have hh := star_layers (measurable_const.indicator hm :
    Measurable (S.indicator (fun _ => (1:ℝ≥0∞))))
  rw [lintegral_indicator hm,setLIntegral_one,hn,eq_comm,(_root_.tsum_eq_zero_iff (α := ENNReal))] at hh
  have ht := (mul_eq_zero.mp (hh m)).resolve_left (arm_pos m).ne'
  have hw := (mul_eq_zero.mp ((_root_.tsum_eq_zero_iff (α := ENNReal)).mp ht n)).resolve_left (arm_pos n).ne'
  have hp : Measurable (pairStar (m:=m) (n:=n)) :=
    (measurable_sigma_mk_of m).prodMap (measurable_sigma_mk_of n)
  change (∫⁻ x,(pairStar ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) x ∂pairLaw m n) = 0 at hw
  rw [lintegral_indicator (hm.preimage hp),setLIntegral_one] at hw
  exact ae_iff.mpr (measure_mono_null (fun x hx => @hS (pairStar x) hx) hw)

abbrev placeV (x : rawPair m n) := PhysicalClauseIndex (gatherStar (pairStar x))

def vip (x : rawPair m n) : Fin (n+m) → placeV x :=
  Fin.addCases (m:=n) (n:=m) (motive:=fun _ => placeV x) (fun j => ⟨false,j⟩) (fun j => ⟨true,j⟩)

theorem vip_left (x : rawPair m n) (j : Fin n) :
    vip x (Fin.castAdd m j) = ⟨false,j⟩ := 
  Fin.addCases_left (m:=n) (n:=m) (motive:=fun _ => placeV x)
    (left:=fun j => ⟨false,j⟩) (right:=fun j => ⟨true,j⟩) j
theorem vip_right (x : rawPair m n) (j : Fin m) :
    vip x (Fin.natAdd n j) = ⟨true,j⟩ :=
  Fin.addCases_right (m:=n) (n:=m) (motive:=fun _ => placeV x)
    (left:=fun j => ⟨false,j⟩) (right:=fun j => ⟨true,j⟩) j

def vi (x : rawPair m n) : Fin (n+m) ≃ placeV x where
  toFun := vip x
  invFun := fun ⟨s,j⟩ => match s with
    | false => Fin.castAdd m j
    | true => Fin.natAdd n j
  left_inv := by
    intro i
    refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) i
    · rw [vip_left]
    · rw [vip_right]
  right_inv := by
    rintro ⟨s,j⟩
    cases s
    · exact vip_left x j
    · exact vip_right x j

@[simp] theorem vi_left (x : rawPair m n) (j : Fin n) :
    vi x (Fin.castAdd m j) = ⟨false,j⟩ := vip_left x j
@[simp] theorem vi_right (x : rawPair m n) (j : Fin m) :
    vi x (Fin.natAdd n j) = ⟨true,j⟩ := vip_right x j

theorem raw_on_layer (x : rawPair m n) (k : Fin (n+m)) :
    rawOneClauseHistory _ (vi x k) =
      (halfFullKernel (vLine x k).1).prod (halfFullKernel (vLine x k).2) := by
  refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) k
  · rw [vi_left]
    change (halfFullKernel (wholeChild (false,j.val,false) (gatherStar (pairStar x)))).prod
      (halfFullKernel (wholeChild (false,j.val,true) (gatherStar (pairStar x)))) = _
    rw [wholeChild_recovers _ _ j.isLt,wholeChild_recovers _ _ j.isLt]
    simp [vLine,pairStar]
  · rw [vi_right]
    change (halfFullKernel (wholeChild (true,j.val,false) (gatherStar (pairStar x)))).prod
      (halfFullKernel (wholeChild (true,j.val,true) (gatherStar (pairStar x)))) = _
    rw [wholeChild_recovers _ _ j.isLt,wholeChild_recovers _ _ j.isLt]
    simp [vLine,pairStar]

theorem line_ae {P : WholeClauseHalf → Prop}
    (h : ∀ᵐ p ∂wholeChildPrior.toMeasure,P p) (m n : ℕ) :
    ∀ᵐ x ∂pairLaw m n,∀ k,P (vLine x k) := by
  apply ae_all_iff.mpr
  intro k
  refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) k
  · simp only [vLine,Fin.addCases_left,pairLaw]
    exact Measure.quasiMeasurePreserving_snd.ae
      ((measurePreserving_eval (μ := fun _ : Fin n => wholeChildPrior.toMeasure) j).quasiMeasurePreserving.ae h)
  · simp only [vLine,Fin.addCases_right,pairLaw]
    exact Measure.quasiMeasurePreserving_fst.ae
      ((measurePreserving_eval (μ := fun _ : Fin m => wholeChildPrior.toMeasure) j).quasiMeasurePreserving.ae h)

#print axioms on_layer
#print axioms raw_on_layer
#print axioms line_ae
end Response.SATModel.ReverseReport.Cavity
