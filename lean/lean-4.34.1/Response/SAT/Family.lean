module

public import Response.SAT.Sample
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section
open Filter Finset Real MeasureTheory
noncomputable section
namespace Response.SAT.Reflection
open Disk

variable {X ι : Type} [MeasurableSpace X] [Fintype ι]
  {K : X → X → ℝ} {P : X → Prop}

theorem averaged (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ i, ∀ᵐ u ∂μ i, P u)
    (hK : ∀ u v, K u v = K v u)
    (hm : Measurable (fun p : X × X => K p.1 p.2))
    (hi : ∀ i j, Integrable (fun p : X × X => K p.1 p.2) ((μ i).prod (μ j)))
    (ht : ∀ (β : Type) [Fintype β] (x : β → X), (∀ i, P (x i)) → Positive (fun i j => K (x i) (x j))) :
    Positive (fun i j => ∫ p : X × X, K p.1 p.2 ∂(μ i).prod (μ j)) := by
  classical
  intro c
  let ν := Measure.pi μ
  let L := fun (x y : ι → X) => ∑ i, ∑ j, c i*c j*K (x i) (y j)
  let F := fun (i j : ι) => Prod.map (Function.eval i : (ι → X) → X) (Function.eval j : (ι → X) → X)
  have he (i j : ι) : MeasurePreserving (F i j) (ν.prod ν) ((μ i).prod (μ j)) :=
    (measurePreserving_eval μ i).prod (measurePreserving_eval μ j)
  have hw (i j : ι) : Integrable (fun p : (ι → X) × (ι → X) => c i*c j*K (p.1 i) (p.2 j))
      (ν.prod ν) := ((he i j).integrable_comp_of_integrable (hi i j)).const_mul _
  have hx (i : ι) : Integrable (fun p : (ι → X) × (ι → X) => ∑ j, c i*c j*K (p.1 i) (p.2 j))
      (ν.prod ν) := integrable_finsetSum _ (fun j _ => hw i j)
  have hl : 0 ≤ ∫ p : (ι → X) × (ι → X), L p.1 p.2 ∂ν.prod ν := by
    refine sample (P := fun x => ∀ i, P (x i)) ?_ ?_ ?_
      (integrable_finsetSum _ (fun i _ => hx i)) ?_
    · exact ae_all_iff.mpr (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hp i))
    · intro u v
      unfold L
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hK,mul_comm (c i)]
    · exact Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ =>
        measurable_const.mul (hm.comp (he i j).measurable)))
    · intro n x h b
      have hh := ht (Fin n × ι) (fun p => x p.1 p.2) (fun p => h p.1 p.2) (fun p => b p.1*c p.2)
      convert hh using 1
      simp only [L,Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i' _
      apply sum_congr rfl
      intro j' _
      ring
  apply hl.trans_eq
  unfold L
  rw [integral_finsetSum _ (fun i _ => hx i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hw i j)]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [integral_const_mul,← (he i j).map_eq,integral_map (he i j).measurable.aemeasurable
    hm.aestronglyMeasurable]
  rfl
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.averaged
