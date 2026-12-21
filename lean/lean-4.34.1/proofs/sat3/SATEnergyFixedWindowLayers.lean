module

public import SATEnergyFixedWindowBareTags
public import SATEnergyActualPositiveWordPalm
@[expose] public section

/-! Keep both Poisson arm counts fixed before exposing any histories. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

def armCost (m : ℕ) := ENNReal.ofReal (poissonMass (max Boundary.rate 0) m)
abbrev rawArm (m : ℕ) := Fin m → WholeClauseHalf
abbrev rawPair (m n : ℕ) := rawArm m × rawArm n
def pairLaw (m n : ℕ) : Measure (rawPair m n) :=
  (piReport wholeChildPrior.toMeasure m).prod (piReport wholeChildPrior.toMeasure n)

instance (m n : ℕ) : IsProbabilityMeasure (pairLaw m n) := by
  unfold pairLaw
  infer_instance

def pairStar {m n : ℕ} (x : rawPair m n) : WholeStar := (⟨m,x.1⟩,⟨n,x.2⟩)

theorem star_layers {F : WholeStar → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂wholeStarLaw) =
      ∑' m, armCost m * ∑' n, armCost n *
        ∫⁻ x, F (pairStar x) ∂pairLaw m n := by
  rw [actualStar_integral_positive_layers hF]
  apply tsum_congr
  intro m
  apply congrArg (fun u => armCost m * u)
  let H : rawArm m × CountedReport WholeClauseHalf → WholeStar :=
    Prod.map (Sigma.mk (β:=fun n : ℕ=>Fin n→WholeClauseHalf) m) id
  have hm : Measurable H := (measurable_sigma_mk_of m).prodMap measurable_id
  change (∫⁻ u,F (H u) ∂(piReport wholeChildPrior.toMeasure m).prod
    (Measure.sum (fun n=>armCost n • (arityLayer wholeChildPrior n).toMeasure))) = _
  rw [Measure.prod_sum_right,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul]
  apply congrArg (fun u => armCost n * u)
  let J : rawPair m n → rawArm m × CountedReport WholeClauseHalf :=
    Prod.map id (Sigma.mk (β:=fun n : ℕ=>Fin n→WholeClauseHalf) n)
  have hj : Measurable J := measurable_id.prodMap (measurable_sigma_mk_of n)
  change _ = ∫⁻ u,(F ∘ H) (J u) ∂pairLaw m n
  rw [← lintegral_map (hF.comp hm) hj]
  congr 1
  unfold J pairLaw
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_sigma_mk_of n),Measure.map_id]
  rfl

def armTicket (m n : ℕ) : PublicType :=
  ⟨n+m,Fin.addCases (fun _ => false) (fun _ => true)⟩

theorem pairNeg {m n d : ℕ} (x : rawPair m n) (r : MarkedPath) (j : Fin n) :
    (actualVariableSignedWord d (pairStar x,r)).2 (Fin.castAdd m j) =
      variablePortSymbol d false j.val (pairStar x,r) :=
  Fin.addCases_left (m:=n) (n:=m) (motive:=fun _ => SignedLiteralEdgeReport d)
    (left:=fun i => (false,(variablePortSymbol d false i.val (pairStar x,r)).2))
    (right:=fun i => (true,(variablePortSymbol d true i.val (pairStar x,r)).2)) j

theorem pairPos {m n d : ℕ} (x : rawPair m n) (r : MarkedPath) (j : Fin m) :
    (actualVariableSignedWord d (pairStar x,r)).2 (Fin.natAdd n j) =
      variablePortSymbol d true j.val (pairStar x,r) :=
  Fin.addCases_right (m:=n) (n:=m) (motive:=fun _ => SignedLiteralEdgeReport d)
    (left:=fun i => (false,(variablePortSymbol d false i.val (pairStar x,r)).2))
    (right:=fun i => (true,(variablePortSymbol d true i.val (pairStar x,r)).2)) j

theorem pairTicket {m n d : ℕ} (x : rawPair m n) (r : MarkedPath) :
    wordTicket false (actualVariableSignedWord d (pairStar x,r)) = armTicket m n := by
  apply congrArg (fun b => (⟨n+m,b⟩ : PublicType))
  change (fun i : Fin (n+m) => ((actualVariableSignedWord d (pairStar x,r)).2 i).1) =
    (Fin.addCases (fun _ : Fin n => false) (fun _ : Fin m => true) : Fin (n+m) → Bool)
  funext i
  refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) i
  · exact (congrArg Prod.fst (pairNeg (d:=d) x r j)).trans
      (Fin.addCases_left (motive:=fun _ => Bool) (left:=fun _ => false)
        (right:=fun _ : Fin m => true) j).symm
  · exact (congrArg Prod.fst (pairPos (d:=d) x r j)).trans
      (Fin.addCases_right (motive:=fun _ => Bool) (left:=fun _ : Fin n => false)
        (right:=fun _ => true) j).symm

def layerBill {d : ℕ} (f : Written d → ℝ≥0∞) (m n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ r,f (actualVariableSignedWord d (pairStar x,r))
    ∂rootedVariableMarkedKernel (pairStar x) ∂pairLaw m n

theorem variableByCounts {d : ℕ} (t : PublicType) (f : Written d → ℝ≥0∞) :
    (∑' w, wordRate d false t w * f ⟨t.1,w⟩) =
      ∑' m, armCost m * ∑' n, armCost n *
        if armTicket m n = t then layerBill f m n else 0 := by
  let _ : MeasurableSingletonClass (Written d) := countedReport_singleton
  have hm : Measurable (atTicket false t f) := measurable_of_countable _
  have h := (hm.comp (actualVariableSignedWord_measurable d)).lintegral_kernel_prod_right'
    (κ:=rootedVariableMarkedKernel)
  change Measurable (fun p : WholeStar => ∫⁻ r, atTicket false t f (actualVariableSignedWord d (p,r))
    ∂rootedVariableMarkedKernel p) at h
  rw [wordRateVariable,star_layers h]
  apply tsum_congr
  intro m
  apply congrArg (fun u => armCost m * u)
  apply tsum_congr
  intro n
  apply congrArg (fun u => armCost n * u)
  by_cases he : armTicket m n = t
  · simp only [atTicket,pairTicket,he,↓reduceIte,layerBill]
  · simp only [atTicket,pairTicket,he,↓reduceIte,lintegral_zero]

#print axioms variableByCounts
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
