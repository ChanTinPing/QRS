module

public import SATReverseHellingerTwoRefresh
public import SATEnergyProductRefreshLaw
@[expose] public section

/-! The odd-side cost is a sum of two exact single-address reads.
The intermediate assignment retains the original product law by a
measured coordinate refresh, not by an independence assertion under
the report. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {I A : Type} [Fintype I] [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

def singleLeafFee (F : (I→A) → ℝ) (i : I) : ℝ≥0∞ :=
  ∫⁻ p,ENNReal.ofReal (bernRootSq (F p.1) (F (Function.update p.1 i p.2)))
    ∂((Measure.pi (fun _ : I => μ)).prod μ)

def doubleLeafFee (F : (I→A) → ℝ) (i j : I) : ℝ≥0∞ :=
  ∫⁻ p,ENNReal.ofReal (bernRootSq (F p.1.1)
    (F (Function.update (Function.update p.1.1 i p.1.2) j p.2)))
      ∂(((Measure.pi (fun _ : I => μ)).prod μ).prod μ)

theorem doubleLeafFee_bound {F : (I→A) → ℝ} (hF : Measurable F) (i j : I) :
    doubleLeafFee μ F i j≤2*(singleLeafFee μ F i+singleLeafFee μ F j) := by
  let Q := (Measure.pi (fun _ : I => μ)).prod μ
  let S := Q.prod μ
  let U := fun p : (I→A)×A => Function.update p.1 i p.2
  let D := fun p : ((I→A)×A)×A => (U p.1,p.2)
  let K (k : I) := fun p : (I→A)×A =>
    ENNReal.ofReal (bernRootSq (F p.1) (F (Function.update p.1 k p.2)))
  have hK (k : I) : Measurable (K k) := by
    have hU : Measurable (fun p : (I→A)×A => Function.update p.1 k p.2) := measurable_update'
    have hA : Measurable (fun p : (I→A)×A => F p.1) := hF.comp measurable_fst
    have hB := hF.comp hU
    unfold K bernRootSq
    fun_prop
  have hn (x y : ℝ) : 0≤bernRootSq x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu : MeasurePreserving U Q (Measure.pi (fun _ : I => μ)) :=
    physicalProd_refresh_preserving (I:=I) μ i
  have hm : MeasurePreserving D S Q := hu.prod (MeasurePreserving.id μ)
  have hfst : MeasurePreserving (Prod.fst : ((I→A)×A)×A→(I→A)×A) S Q :=
    measurePreserving_fst
  have hG : Measurable (fun p => K i p.1+K j (D p)) :=
    ((hK i).comp measurable_fst).add ((hK j).comp hm.measurable)
  have hPt (p : ((I→A)×A)×A) :
      ENNReal.ofReal (bernRootSq (F p.1.1) (F (Function.update (U p.1) j p.2)))≤
        2*(K i p.1+K j (D p)) := by
    have h := ENNReal.ofReal_le_ofReal (bernRootSq_triangle_double (F p.1.1) (F (U p.1))
      (F (Function.update (U p.1) j p.2)))
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_add (hn _ _) (hn _ _),
      ENNReal.ofReal_ofNat] at h
    exact h
  unfold doubleLeafFee
  refine (lintegral_mono hPt).trans_eq ?_
  have hK' : Measurable (fun p : ((I→A)×A)×A => K i p.1) := (hK i).comp measurable_fst
  rw [lintegral_const_mul _ hG,lintegral_add_left hK']
  have hI := hfst.lintegral_comp (hK i)
  have hJ := hm.lintegral_comp (hK j)
  change (∫⁻ p,K i p.1 ∂S)=singleLeafFee μ F i at hI
  change (∫⁻ p,K j (D p) ∂S)=singleLeafFee μ F j at hJ
  rw [hI,hJ]

theorem doubleLeafFee_partition_bound {J : Type} [Fintype J] (e : J×Bool ≃ I)
    {F : (I→A)→ℝ} (hF : Measurable F) :
    (∑ l : J,doubleLeafFee μ F (e (l,false)) (e (l,true)))≤2*(∑ i : I,singleLeafFee μ F i) := by
  calc
    _ ≤ ∑ l : J,2*(singleLeafFee μ F (e (l,false))+singleLeafFee μ F (e (l,true))) :=
      Finset.sum_le_sum (fun l _ => doubleLeafFee_bound μ hF _ _)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← e.sum_comp (fun i => singleLeafFee μ F i),Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_bool,add_comm]

#print axioms doubleLeafFee_partition_bound
end Response.SATModel.ReverseReport

