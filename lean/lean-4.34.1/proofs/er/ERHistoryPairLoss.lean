module

public import ERHistoryPairSpread
@[expose] public section

/-! The two-letter mixing loss depends only on the scalar law.
It is uniformly small when the conditional scalars concentrate. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

open SATGraph (cash)

def cellLoss (x : PairLetters k) (i : H.J × H.J) :=
  (∫ z, cash ((edgeLaw hk z).w x) ∂scalarPair H i) - cash ((mixPair hk H i).w x)

theorem loss_sum (i : H.J × H.J) :
    pairLoss hk H i = ∑ x, cellLoss hk H x i := by
  have int (x) : Integrable (fun z => cash ((edgeLaw hk z).w x)) (scalarPair H i) :=
    (Real.continuous_mul_log.comp (edgeLaw_cont hk x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold pairLoss priorCost
  rw [integral_finsetSum _ (fun x _ => int x)]
  simp only [cellLoss,sum_sub_distrib]

theorem cash_modulus {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [Fintype X] (p r : Probe.Law X) (x : X),
      |cash (p.w x) - cash (r.w x)| ≤ ε + C * |p.w x - r.w x| := by
  have c : Continuous (fun t : UnitInterval => cash t.val) :=
    Real.continuous_mul_log.comp continuous_subtypeVal
  obtain ⟨C,nn,h⟩ := compact_modulus c he
  refine ⟨C,nn,fun {X} _ p r x => ?_⟩
  let v (q : Probe.Law X) : UnitInterval :=
    ⟨q.w x,q.nonneg _,(single_le_sum (fun y _ => q.nonneg y) (mem_univ x)).trans_eq q.total⟩
  simpa only [Subtype.dist_eq,Real.dist_eq,v] using h (v p) (v r)

theorem cell_loss_bound (x : PairLetters k) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, ∀ {l : ℕ} (H : History l) (i : H.J × H.J),
      |cellLoss hk H x i| ≤ ε + D * gapPair H i := by
  have p : 0 < ε/3 := by positivity
  obtain ⟨C,nn,h⟩ := cash_modulus p
  obtain ⟨B,_,u⟩ := pair_modulus (f:=fun z => cash ((edgeLaw hk z).w x))
    (Real.continuous_mul_log.comp (edgeLaw_cont hk x)) p
  obtain ⟨A,_,v⟩ := pair_modulus (edgeLaw_cont hk x)
    (show 0 < ε/3/(C+1) by positivity)
  refine ⟨B+C*A,fun {l} H i => ?_⟩
  have e := h (mixPair hk H i) (edgeLaw hk (midPair H i)) x
  have b : |(mixPair hk H i).w x - (edgeLaw hk (midPair H i)).w x| ≤
      ε/3/(C+1) + A * gapPair H i := v H i
  have a : C*(ε/3/(C+1)) ≤ ε/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  unfold cellLoss
  refine (abs_sub_le _ (cash ((edgeLaw hk (midPair H i)).w x)) _).trans ?_
  rw [abs_sub_comm (cash ((edgeLaw hk (midPair H i)).w x))]
  linarith only [e,a,u H i,mul_le_mul_of_nonneg_left b nn]

def entropyLoss := avg (barePair H) (pairLoss hk H)

theorem loss_tendsto (T : ℕ → History l)
    (low : Tendsto (fun n => spread (T n)) atTop (𝓝 0)) :
    Tendsto (fun n => entropyLoss hk (T n)) atTop (𝓝 0) := by
  have one (x : PairLetters k) : Tendsto
      (fun n => avg (barePair (T n)) (cellLoss hk (T n) x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨D,b⟩ := cell_loss_bound hk x (half_pos he)
    have lim := (low.const_mul 2).const_mul D
    filter_upwards [lim.eventually (gt_mem_nhds (show D*(2*0) < ε/2 by linarith))]
      with n hn
    rw [Real.dist_eq,sub_zero]
    have cmp := Probe.mono (barePair (T n)) (b (T n))
    rw [Probe.add,avg_const,Probe.scale,mean_gap] at cmp
    refine lt_of_le_of_lt (b:=avg (barePair (T n)) (fun i => |cellLoss hk (T n) x i|)) ?_
      (by linarith only [hn,cmp])
    unfold avg
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (Probe.Law.nonneg _ _)]
  have sum := tendsto_finsetSum univ (fun x _ => one x)
  simp only [sum_const_zero] at sum
  refine sum.congr' (Eventually.of_forall fun n => ?_)
  simp only [entropyLoss,avg,loss_sum,mul_sum]
  exact sum_comm

#print axioms loss_tendsto
end Response.ERLower.WordKernel
