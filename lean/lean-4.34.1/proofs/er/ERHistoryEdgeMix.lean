module

public import ERHistoryPair
@[expose] public section

/-! Disintegration of the positive-support socket law as an independent
pair of histories and a mixture of two-letter experiments. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

abbrev barePair := SATGraph.joint H.ν (fun _ => H.ν)

theorem barePair_cost : priorCost (barePair H) = 2 * priorCost H.ν := by
  simp only [priorCost,barePair,SATGraph.joint,Fintype.sum_prod_type,cash_mul,sum_add_distrib,
    ← mul_sum,← sum_mul,H.ν.total,mul_one,one_mul,two_mul]

abbrev scalarPair (i : H.J × H.J) :=
  (H.U i.1).toMeasure.prod (H.U i.2).toMeasure

def mixPair (i : H.J × H.J) := blend (scalarPair H i) (edgeLaw hk) (edgeLaw_cont hk)

def edgeLayout (J : Type) (k : ℕ) : Tag J k ≃ (J × J) × PairLetters k where
  toFun a := ((a.1.1,a.2.1),(a.1.2,a.2.2))
  invFun a := ((a.1.1,a.2.1),(a.1.2,a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_weight (i : H.J × H.J) (x : PairLetters k) :
    (barePair H).w i * (mixPair hk H i).w x =
      edgeMass hk H.ν H.U ((edgeLayout H.J k).symm (i,x)) := by
  have int := (omega_cont hk x.1 x.2).integrable_of_hasCompactSupport
    (μ:=scalarPair H i) (HasCompactSupport.of_compactSpace _)
  have he : (mixPair hk H i).w x = ∫ s, shoulder hk (H.U i.2) x.1 x.2 s ∂(H.U i.1).toMeasure :=
    integral_prod _ int
  rw [he]
  simp only [barePair,SATGraph.joint,edgeMass,edgeLayout,Equiv.coe_fn_symm_mk]
  ring

theorem live_avg {A : Type} [Fintype A] (π : Stars l A k) (f : A → ℝ) :
    avg (Macro.marginal hd (Stock.compress hd π)) (fun a => f a.val) = avg (Macro.marginal hd π) f := by
  rw [marginal_avg,marginal_avg]
  refine Stock.palm_eq hd π
    (fun _ w => ∑ i, f (w i).tag.val) (fun _ w => ∑ i, f (w i).tag) ?_
  intro j w hw
  simp only [Stock.map_tag hd π w hw]

theorem pair_mix (hs : Stationary hk H.ν H.U hd H.build) (f : Tag H.J k → ℝ) :
    avg (portLaw hd hk H) (fun a => f a.val) =
      avg (barePair H) (fun i => avg (mixPair hk H i) (fun x =>
        f ((edgeLayout H.J k).symm (i,x)))) := by
  rw [portLaw,actual,live_avg,avg,← (edgeLayout H.J k).symm.sum_comp,Fintype.sum_prod_type]
  simp only [avg,Macro.marginal,supply_eq hk H.ν H.U hd H.build hs,mul_sum,← mul_assoc,pair_weight]

#print axioms pair_mix
end Response.ERLower.WordKernel
