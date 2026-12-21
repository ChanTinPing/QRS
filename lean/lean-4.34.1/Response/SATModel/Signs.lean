module

public import Response.SATModel.RootPrice
@[expose] public section

/-!
# A two-sided transfer of the computed prices

All signs below are transferred to actual stationary laws. The strongest
point is asymmetric: the upper comparison needs the absolute size of the
root gap, while the lower uses only its sign.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Filter Upper
open ER (Law)
open scoped RealInnerProductSpace

variable {d : ℝ} {P T C : Law}

theorem two_prices (hd : d ∈ Band) (hc : Alive C)
    (ht : T = updateLaw (arm d C)) (hp : SAT.Regular P) (hx : SAT.scalar d P = P) :
    2*d/3 * (rootGap T C - bill3 T P) ≤ score d P - flatScore d C ∧
    score d P - flatScore d C ≤ 2*d/3 * rootGap P C := by
  obtain ⟨hl,hu⟩ := ledger_tangents hc (alive_warning hp) (pad_pos hd).le
  rw [state,← ht,movement,inner_sub_right] at hl
  rw [state,update_warning,hx,movement,inner_sub_right,edge_pair hp] at hu
  unfold rootGap bill3 score flatScore
  constructor
  · linarith only [hl]
  · linarith only [hu]

theorem price_identity (ht : SAT.Regular T) (P C : Law) :
    rootGap P C = bill3 P T + rootGap T C +
      3*⟪vector P-vector T,movement C (warning T)⟫ := by
  rw [rootGap,rootGap,bill3,movement,inner_sub_left,inner_sub_right,inner_sub_right,
    edge_pair ht]
  ring

theorem close_gap (hp : P ∈ fixedBall T) (ht : T ∈ Box)
    (he : ‖movement C (warning T)‖ ≤ 0.00000000005) :
    rootGap P C ≤ rootGap T C + 0.00000000000000004 := by
  have hh : gridWeight.size (vector P-vector T) ≤ 0.000000003 := hp.2
  have hv := pow_le_pow_left₀ (gridWeight.size_nonneg _) hh 2
  have hn : ‖vector P-vector T‖ ≤ 0.00000004 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [gridWeight.size_low (fun i => (grid_span i).1) (vector P-vector T),hv]
  have hz := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hn he (norm_nonneg _) (by norm_num)))
  rw [price_identity ht.2.1]
  linarith only [bill_small hp.1 ht,hv,hz]

theorem Seed.prices (hd : d ∈ Band) (hc : Seed d C) (hs : Screen d) (hu : reciprocal C ≤ 5)
    (hp : P ∈ Box) (hx : SAT.scalar d P = P) :
    -0.00000000000000012 ≤ score d P - flatScore d C ∧
    score d P - flatScore d C ≤ 0.0000000000005 := by
  obtain ⟨Q,hQ,_,huniq⟩ := selected_cell hc hd hs
  have he : P ∈ fixedBall (updateLaw (arm d C)) := huniq _ hp hx ▸ hQ
  have hn : gridWeight.size (vector (updateLaw (arm d C))-vector P) ≤ 0.000000003 :=
    (gridWeight.size_sub _ _).trans_le he.2
  have hv := pow_le_pow_left₀ (gridWeight.size_nonneg _) hn 2
  have hz := (close_gap he hc.output hc.residual).trans
    (add_le_add_left (root_gap_small hc.output hc.alive hu hc.residual) _)
  have hl : -0.000000000000000027 ≤
      rootGap (updateLaw (arm d C)) C - bill3 (updateLaw (arm d C)) P := by
    linarith only [hv,bill_small hc.output hp,root_gap_nonneg hc.output.2.1 hc.alive]
  have hd' : 0 ≤ 2*d/3 := by linarith only [hd.1]
  obtain ⟨h₁,h₂⟩ := two_prices hd hc.alive rfl hp.2.1 hx
  exact ⟨le_trans (by linarith only [hd.2]) ((mul_le_mul_of_nonneg_left hl hd').trans h₁),
    ((h₂.trans (mul_le_mul_of_nonneg_left hz hd')).trans (by linarith only [hd.2]))⟩

#print axioms Seed.prices
end Response.SATModel.Field
