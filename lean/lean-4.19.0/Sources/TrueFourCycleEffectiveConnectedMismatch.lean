module

public import TrueFourCycleEffectiveCovarianceMismatch
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_unit_finset_prod {I : Type*} (S : Finset I) (f : I→ℝ)
    (h : ∀ i,f i∈Set.Icc (0:ℝ) 1) : (∏ i∈S,f i)∈Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun i _=>(h i).1),prod_le_one₀ (fun i _=>(h i).1) (fun i _=>(h i).2)⟩

theorem effective_unit_finset_prod_lipschitz {I : Type*} [DecidableEq I]
    (S : Finset I) (f g : I→ℝ) (hf : ∀ i,f i∈Set.Icc (0:ℝ) 1) (hg : ∀ i,g i∈Set.Icc (0:ℝ) 1) :
    |(∏ i∈S,f i)-(∏ i∈S,g i)|≤∑ i∈S,|f i-g i| := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    exact (effective_unit_product_lipschitz (hf a) (effective_unit_finset_prod S f hf)
      (hg a) (effective_unit_finset_prod S g hg)).trans (add_le_add_right ih _)

def effectiveConnectedReadMoment {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) (F : I→X→ℝ) : ℝ :=
  (∫ x,∏ i,F i x ∂P) - ∏ i,∫ x,F i x ∂P

theorem effective_bounded_connected_moment_mismatch {I X : Type*}
    [Fintype I] [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (F G : I→X→ℝ)
    (hF : ∀ i,Measurable (F i)) (hG : ∀ i,Measurable (G i))
    (bF : ∀ i x,F i x∈Set.Icc (0:ℝ) 1) (bG : ∀ i x,G i x∈Set.Icc (0:ℝ) 1) :
    |effectiveConnectedReadMoment P F-effectiveConnectedReadMoment P G| ≤
      2*∑ i,(P {x | F i x≠G i x}).toReal := by
  classical
  let ε (i : I) := (P {x | F i x≠G i x}).toReal
  have fI i := effective_integrable_unit_read P (F i) (hF i) (bF i)
  have gI i := effective_integrable_unit_read P (G i) (hG i) (bG i)
  have hL (i : I) : (∫ x,|F i x-G i x| ∂P)≤ε i :=
    effective_unit_read_l1_le_mismatch P (F i) (G i) (hF i) (hG i) (bF i) (bG i)
  have hJ (H : I→X→ℝ) (hH : ∀ i,Measurable (H i)) (bH : ∀ i x,H i x∈Set.Icc (0:ℝ) 1) :
      Integrable (fun x=>∏ i,H i x) P :=
    effective_integrable_unit_read P _ (Finset.measurable_prod _ (fun i _=>hH i)) (fun x=>
      effective_unit_finset_prod Finset.univ (fun i=>H i x) (fun i=>bH i x))
  have hIF := hJ F hF bF
  have hIG := hJ G hG bG
  have hJoint : |(∫ x,∏ i,F i x∂P)-(∫ x,∏ i,G i x∂P)|≤∑ i,ε i := by
    refine (effective_unit_read_mean_l1_bound P _ _ hIF hIG).trans ?_
    calc
      _ ≤ ∫ x,∑ i,|F i x-G i x|∂P :=
        integral_mono (hIF.sub hIG).abs (integrable_finsetSum _ (fun i _=>((fI i).sub (gI i)).abs))
          (fun x=>effective_unit_finset_prod_lipschitz Finset.univ (fun i=>F i x) (fun i=>G i x)
            (fun i=>bF i x) (fun i=>bG i x))
      _ = ∑ i,∫ x,|F i x-G i x|∂P := integral_finsetSum _ (fun i _=>((fI i).sub (gI i)).abs)
      _ ≤ _ := sum_le_sum (fun i _=>hL i)
  have hProd : |(∏ i,∫ x,F i x∂P)-(∏ i,∫ x,G i x∂P)|≤∑ i,ε i := by
    refine (effective_unit_finset_prod_lipschitz Finset.univ (fun i=>∫ x,F i x∂P)
      (fun i=>∫ x,G i x∂P) (fun i=>effective_unit_expectation P _ (hF i) (bF i))
      (fun i=>effective_unit_expectation P _ (hG i) (bG i))).trans ?_
    exact sum_le_sum (fun i _=>(effective_unit_read_mean_l1_bound P _ _ (fI i) (gI i)).trans (hL i))
  unfold effectiveConnectedReadMoment
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by
    have H := add_le_add hJoint hProd
    change _≤2*(∑ i,ε i)
    linarith)

theorem effective_bounded_triple_connected_mismatch {X : Type*}
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (F G : Fin 3→X→ℝ)
    (hF : ∀ i,Measurable (F i)) (hG : ∀ i,Measurable (G i))
    (bF : ∀ i x,F i x∈Set.Icc (0:ℝ) 1) (bG : ∀ i x,G i x∈Set.Icc (0:ℝ) 1) :
    |((∫ x,F 0 x*F 1 x*F 2 x∂P)-(∫ x,F 0 x∂P)*(∫ x,F 1 x∂P)*(∫ x,F 2 x∂P)) -
      ((∫ x,G 0 x*G 1 x*G 2 x∂P)-(∫ x,G 0 x∂P)*(∫ x,G 1 x∂P)*(∫ x,G 2 x∂P))| ≤
      2*∑ i,(P {x | F i x≠G i x}).toReal := by
  simpa [effectiveConnectedReadMoment,Fin.prod_univ_succ,mul_assoc] using
    effective_bounded_connected_moment_mismatch P F G hF hG bF bG

#print axioms effective_bounded_connected_moment_mismatch
#print axioms effective_bounded_triple_connected_mismatch
end
end JSP960.TrueFourCycle
