module

public import SATReverseStarPartition
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}


local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

theorem ae_cGood (A : VPost K ν) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => Vground), cGood A x := by
  have h : ∀ᵐ y ∂Vground, (Vprior y).val < 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae goodBare_ae] with y hy
    exact hy.2 []
  have hs (i : Fin 3) :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin 3 => Vground) (i:=i)).eventually (A.cell.and h)
  filter_upwards [ae_all_iff.mpr hs] with x hx
  refine ⟨fun i => (hx i).1,?_⟩
  rw [c_partition]
  refine sub_pos.mpr ((mul_le_of_le_one_right (Vprior (x 0)).property.1 ?_).trans_lt (hx 0).2)
  exact (mul_le_of_le_one_right (Vprior (x 1)).property.1 (Vprior (x 2)).property.2).trans
    (Vprior (x 1)).property.2

theorem ae_vGood (B : CPost K κ) (m n : ℕ) :
    ∀ᵐ x ∂pairLaw m n, vGood B x := by
  have h : ∀ᵐ y ∂Cground, (Cprior y).val < 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae goodBare_ae] with y hy
    exact (mul_le_of_le_one_right (y.1 0).property.1 (y.2 0).property.2).trans_lt (hy.2 [])
  have hs (a : ℕ) (i : Fin a) :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin a => Cground) (i:=i)).eventually (B.cell.and h)
  change ∀ᵐ x ∂(Measure.pi (fun _ : Fin m=>Cground)).prod
    (Measure.pi (fun _ : Fin n=>Cground)),vGood B x
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr (hs m)),
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr (hs n))] with x hm hn
  refine ⟨fun i => ?_,?_⟩
  · induction i using Fin.addCases with
    | left k => simpa only [vLine,Fin.addCases_left] using (hn k).1
    | right k => simpa only [vLine,Fin.addCases_right] using (hm k).1
  · rw [v_partition]
    simp only [Function.comp_apply,vLine,Fin.addCases_left,Fin.addCases_right]
    refine SAT.W_pos (Finset.prod_pos fun i _=>sub_pos.mpr (hm i).2)
      (Finset.prod_nonneg fun i _=>(sub_pos.mpr (hn i).2).le)
      (Finset.prod_le_one₀ (fun i _=>(sub_pos.mpr (hn i).2).le) ?_)
    exact fun i _=>sub_le_self _ (Cprior (x.2 i)).property.1

#print axioms ae_cGood
#print axioms ae_vGood
end Response.SATModel.ReverseReport.Cavity
