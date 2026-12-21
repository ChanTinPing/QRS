module

public import SATEnergyActualStreamOnwardLimit
public import SATEnergyOneLayerMarkovBudget
@[expose] public section

/-! 

The final root in the factory is a uniformly selected clause, not a
size-biased variable and not a clause already paid once by density.
The exact three named ports turn the common signed-edge L1 estimate
into continuity of a bounded product at this actual clause root. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

theorem actualClauseRoot_sum_eq_named (E : SignedClauseWorld×ℕ→ℝ≥0∞) (hE : Measurable E) :
    (∫⁻ w,∑ j : Fin 3,E (w,j.val) ∂actualClauseSignedWordBase) =
      (ENNReal.ofReal Boundary.density)⁻¹ *
        ∫⁻ p,E p ∂actualClauseNamedWorldLaw := by
  let β := ENNReal.ofReal Boundary.density
  have hPos : 0<Boundary.density := by
    have h := Boundary.rate_pos
    change 0<3*Boundary.density/2 at h
    linarith
  have hb : β≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr hPos)
  have hBt : β≠⊤ := ENNReal.ofReal_ne_top
  unfold actualClauseNamedWorldLaw
  rw [lintegral_namedPhysicalPorts _ (measurable_const : Measurable (fun _ : SignedClauseWorld=>3)) hE,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel hb hBt,one_mul]

theorem trueClauseRoot_stream_read_small (E : ℕ→SignedLiteralStream→ℝ≥0∞)
    (hE : ∀ n,Measurable (E n))
    (hLim : Tendsto (fun n=>∫⁻ w,E n (actualVariableNamedStream w) ∂actualVariableNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=>
      ∫⁻ w,∑ j : Fin 3,E n (actualClauseNamedStream (w,j.val)) ∂actualClauseSignedWordBase) atTop (𝓝 0) := by
  have hMap (n : ℕ) :
      (∫⁻ w,E n (actualClauseNamedStream w) ∂actualClauseNamedWorldLaw) =
        ∫⁻ w,E n (actualVariableNamedStream w) ∂actualVariableNamedWorldLaw := by
    rw [← lintegral_map (hE n) actualClauseNamedStream_measurable,
      ← lintegral_map (hE n) actualVariableNamedStream_measurable,actualNamedWorld_shared_stream]
  have hEq (n : ℕ) :
      (∫⁻ w,∑ j : Fin 3,E n (actualClauseNamedStream (w,j.val)) ∂actualClauseSignedWordBase) =
        (ENNReal.ofReal Boundary.density)⁻¹ *
          ∫⁻ w,E n (actualVariableNamedStream w) ∂actualVariableNamedWorldLaw := by
    refine (actualClauseRoot_sum_eq_named _ ((hE n).comp actualClauseNamedStream_measurable)).trans ?_
    exact congrArg (fun x : ℝ≥0∞=>(ENNReal.ofReal Boundary.density)⁻¹*x) (hMap n)
  simp_rw [hEq]
  have hPos : 0<Boundary.density := by
    have h := Boundary.rate_pos
    change 0<3*Boundary.density/2 at h
    linarith
  have ht : (ENNReal.ofReal Boundary.density)⁻¹≠⊤ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hPos))
  simpa only [mul_zero] using (ENNReal.Tendsto.const_mul (a:=(ENNReal.ofReal Boundary.density)⁻¹) hLim (Or.inr ht))

def trueClauseRootProduct (F : Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (w : SignedClauseWorld) : ℝ :=
  ∏ j : Fin 3,(F j (actualClauseNamedStream (w,j.val))).val

theorem trueClauseRoot_product_small
    (F : ℕ→Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1)) (G : Fin 3→SignedLiteralStream→(Set.Icc (0:ℝ) 1))
    (hF : ∀ n j,Measurable (F n j)) (hG : ∀ j,Measurable (G j))
    (hLim : ∀ j,Tendsto (fun n=>∫⁻ w,ENNReal.ofReal
      |(F n j (actualVariableNamedStream w)).val-(G j (actualVariableNamedStream w)).val|
      ∂actualVariableNamedWorldLaw) atTop (𝓝 0)) :
    Tendsto (fun n=> ∫⁻ w,ENNReal.ofReal |trueClauseRootProduct (F n) w-trueClauseRootProduct G w|
        ∂actualClauseSignedWordBase) atTop (𝓝 0) := by
  let E := fun j : Fin 3=>fun n z=>ENNReal.ofReal |(F n j z).val-(G j z).val|
  have hE (j : Fin 3) (n : ℕ) : Measurable (E j n) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_subtypeVal.comp (hF n j)).sub
      (measurable_subtypeVal.comp (hG j))))
  have hh (j : Fin 3) := trueClauseRoot_stream_read_small (E j) (hE j) (hLim j)
  have hTot : Tendsto (fun n=>∑ j : Fin 3,∫⁻ w,∑ k : Fin 3,
    E j n (actualClauseNamedStream (w,k.val)) ∂actualClauseSignedWordBase) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _=>hh j)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hTot ε hε] with n hn
  refine le_trans ?_ hn
  rw [← lintegral_finsetSum]
  · apply lintegral_mono
    intro w
    let a := fun j : Fin 3=>(F n j (actualClauseNamedStream (w,j.val))).val
    let b := fun j : Fin 3=>(G j (actualClauseNamedStream (w,j.val))).val
    have h := unit_product_sub_le_abs_sum Finset.univ a b
      (fun j=>(F n j (actualClauseNamedStream (w,j.val))).property)
      (fun j=>(G j (actualClauseNamedStream (w,j.val))).property)
    change ENNReal.ofReal |(∏ j,a j)-(∏ j,b j)|≤_
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)]
    exact sum_le_sum (fun j _=>Finset.single_le_sum (f:=fun k : Fin 3 => E j n (actualClauseNamedStream (w,k.val))) (fun _ _=>zero_le) (mem_univ j))
  · intro j _
    exact Finset.measurable_sum Finset.univ (fun k _=>(hE j n).comp
      (actualClauseNamedStream_measurable.comp (measurable_id.prodMk measurable_const)))

#print axioms actualClauseRoot_sum_eq_named
#print axioms trueClauseRoot_product_small
end Response.SATModel.EnergyBridge
