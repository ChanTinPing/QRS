module

public import SATEnergyFixedWindowLayers
public import SATEnergyFixedWindowGrow
@[expose] public section

/-! At fixed arm sizes the public signs are deterministic. The incoming
bare clause words nevertheless remain independent *as whole labels*. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

variable {d m n : ℕ}

def arrayHit (s : Bool) (a : ∀ n : ℕ, Fin n → Tag d (!s)) (w : Written d) : ℝ≥0∞ :=
  if (fun i => tag (!s) (w.2 i)) = a w.1 then 1 else 0

def arrayFee (s : Bool) (a : ∀ n : ℕ, Fin n → Tag d (!s)) (w : Written d) : ℝ≥0∞ :=
  ∏ i, tagMass (d:=d) (!s) (a w.1 i)

def joinTags (d : ℕ) (x : rawPair m n) : Fin (n+m) → CLabel d :=
  Fin.addCases (fun i => cShape d (x.2 i)) (fun j => cShape d (x.1 j))

theorem tags_variable (d : ℕ) (x : rawPair m n) (r : MarkedPath) :
    (fun i => tag true ((actualVariableSignedWord d (pairStar x,r)).2 i)) = joinTags d x := by
  funext i
  refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) i
  · refine (congrArg (tag (d:=d) true) (pairNeg (d:=d) x r j)).trans ?_
    simp only [joinTags,Fin.addCases_left]
    change cShape d (rawClauseAt j.val ⟨n,x.2⟩) = cShape d (x.2 j)
    exact congrArg (cShape d) (rawClauseAt_owner ⟨n,x.2⟩ j)
  · refine (congrArg (tag (d:=d) true) (pairPos (d:=d) x r j)).trans ?_
    simp only [joinTags,Fin.addCases_right]
    change cShape d (rawClauseAt j.val ⟨m,x.1⟩) = cShape d (x.1 j)
    exact congrArg (cShape d) (rawClauseAt_owner ⟨m,x.1⟩ j)

def boxTags (a : Fin n → CLabel d) : Set (rawArm n) :=
  univ.pi fun i => {z | cShape d z = a i}

theorem boxTags_m (a : Fin n → CLabel d) : MeasurableSet (boxTags a) :=
  MeasurableSet.univ_pi fun _ => (cShape_m d) (measurableSet_singleton _)

theorem boxTags_mass (a : Fin n → CLabel d) :
    piReport wholeChildPrior.toMeasure n (boxTags a) =
      ∏ i, tagMass (d:=d) true (a i) := by
  unfold piReport boxTags
  rw [Measure.pi_pi]
  simp_rw [incomingC]

theorem joinTags_box (a : Fin (n+m) → CLabel d) :
    {x : rawPair m n | joinTags d x = a} =
      boxTags (fun j : Fin m => a (Fin.natAdd n j)) ×ˢ
      boxTags (fun i : Fin n => a (Fin.castAdd m i)) := by
  ext x
  change joinTags d x = a ↔ x.1 ∈ _ ∧ x.2 ∈ _
  simp only [boxTags,Set.mem_pi,mem_univ,true_implies,mem_ofPred_eq]
  constructor
  · intro h
    subst a
    simp [joinTags,Fin.addCases_right]
  · rintro ⟨h,k⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [joinTags,Fin.addCases_left] using k j
    · simpa only [joinTags,Fin.addCases_right] using h j

theorem tagLayer (a : ∀ n : ℕ, Fin n → Tag d (!false)) (m n : ℕ) :
    layerBill (arrayHit (d:=d) false a) m n = layerBill (arrayFee (d:=d) false a) m n := by
  let b : Fin (n+m) → CLabel d := a (n+m)
  let T := {x : rawPair m n | joinTags d x = b}
  have ht : MeasurableSet T := by
    unfold T
    rw [joinTags_box b]
    exact (boxTags_m _).prod (boxTags_m _)
  have he : layerBill (arrayHit (d:=d) false a) m n = pairLaw m n T := by
    rw [← lintegral_indicator_one ht]
    apply lintegral_congr
    intro x
    have hh (r : MarkedPath) : arrayHit (d:=d) false a (actualVariableSignedWord d (pairStar x,r)) =
        T.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      unfold arrayHit
      split <;> rename_i he
      · have hx : x ∈ T := (tags_variable d x r).symm.trans he
        exact (Set.indicator_of_mem hx (fun _ => (1 : ℝ≥0∞))).symm
      · have hx : x ∉ T := fun h => he ((tags_variable d x r).trans h)
        exact (Set.indicator_of_notMem hx (fun _ => (1 : ℝ≥0∞))).symm
    simp only [hh,lintegral_const,measure_univ,mul_one]
    rfl
  rw [he]
  unfold T pairLaw
  rw [joinTags_box b,Measure.prod_prod,boxTags_mass,boxTags_mass,mul_comm]
  change _ = ∫⁻ x, ∫⁻ _r, ∏ i, tagMass (d:=d) true (b i)
    ∂rootedVariableMarkedKernel (pairStar x) ∂pairLaw m n
  simp only [lintegral_const,measure_univ,mul_one,Fin.prod_univ_add]

#print axioms tagLayer
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
