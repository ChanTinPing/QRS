module

public import Response.Regular.TwinKeep
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile Response.ER.Warning
open Response.Regular.Residual Response.Regular.Coloured
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {k n : ℕ} {p η δ : ℝ} {g : FixedInput (Fin k) n p}

theorem filtered {I : Type} (s : Finset I) (a b c d e : I → Prop)
    [DecidablePred a] [DecidablePred (fun i => ¬b i)] [DecidablePred (fun i => ¬c i)]
    [DecidablePred (fun i => ¬d i)] [DecidablePred (fun i => ¬e i)]
    [DecidablePred (fun i => a i ∧ b i ∧ c i ∧ d i ∧ e i)] :
    ((s.filter a).card:ℝ) ≤
      ((s.filter fun i => a i ∧ b i ∧ c i ∧ d i ∧ e i).card:ℝ) +
      (s.filter fun i => ¬b i).card + (s.filter fun i => ¬c i).card +
      (s.filter fun i => ¬d i).card + (s.filter fun i => ¬e i).card := by
  simp only [card_filter,Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> first | norm_num1; done | tauto

theorem drop (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1))
    (δ : ℝ) (r b L : ℕ) (s t : ℝ) :
    testedMean φ (typeSet V P.t) (fun σ m _ => ∀ v, ¬ (groupedNet φ σ).exposed m v) ≤
      permAvg (fun σ => ((restricted P φ δ r b L s t σ).card:ℝ)) +
      testedMean φ (typeSet V P.t) (fun σ m h => ¬ enough (groupedNet φ σ) m h b) +
      testedMean φ (typeSet V P.t) (fun σ m _ => ¬ smallBlocks (groupedNet φ σ) m (t^2/(2*k))) +
      testedMean φ (typeSet V P.t) (fun σ _ _ => ¬ sparseAt (groupedNet φ σ) L s) +
      testedMean φ (typeSet V P.t) (fun σ m h => ¬ NoLargeChanges (groupedNet φ σ) m h k δ r) := by
  simp only [testedMean,permAvg,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  let G := groupedNet φ σ
  have z := filtered (messageFamily φ (typeSet V P.t) σ)
    (fun m => ∀ v, ¬ G.exposed m v)
    (fun m => enough G m (hard G m) b)
    (fun m => smallBlocks G m (t^2/(2*k)))
    (fun _ => sparseAt G L s)
    (fun m => NoLargeChanges G m (hard G m) k δ r)
  convert z using 1
  simp only [restricted,keep,hard,G]
  congr!
  congr 1

end Response.Regular.Twin
